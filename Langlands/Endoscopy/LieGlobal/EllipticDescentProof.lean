import Langlands.Endoscopy.LieGlobal.EllipticDescent
import Langlands.Endoscopy.LieGlobal.TorusSpectrumProof
import Langlands.GroupScheme.Adjoint.AdjointRepresentationFinite
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.ImageProof

/-! # Elliptic support at one extension implies the rational spectral condition -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

set_option maxHeartbeats 1000000 in
theorem HasEllipticCentralizer.spectrum {K : Type u} [Field K] [CharZero K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] {x : Additive (lieKernel H K)}
    (hx : HasEllipticCentralizer x) : HasEllipticSpectrum x := by
  obtain ⟨C, i, A, hA, p, hc, hi, hC, hp, ha⟩ := hx
  let : IsAffineHom C.X.hom := hC.isConnectedReductive_of_fieldSplitting.isAffineHom
  let f := i ≫ p
  have hI : IsTorus (SchematicImage.image f) := hC.isTorus_schematicImage f
  let T : CommGroupScheme (Spec (CommRingCat.of K)) :=
    { SchematicImage.image f with comm := hI.isCommMonObj }
  let : IsAffineHom T.toGrp.X.hom :=
    inferInstanceAs (IsAffineHom (SchematicImage.image f).X.hom)
  let c := Lie.finiteCoordinates H
  refine torusSpectrum c x i hi (A := T) hI ha (SchematicImage.projection f)
    (SchematicImage.inclusion f ≫ hp.adjointDesc c) ?_
  change i ≫ Lie.adjointRepresentation c =
    SchematicImage.projection f ≫ SchematicImage.inclusion f ≫ hp.adjointDesc c
  rw [← Category.assoc, SchematicImage.projection_inclusion]
  exact (Category.assoc i p (hp.adjointDesc c) |>.trans
    (congrArg (i ≫ ·) (hp.comp_adjointDesc c))).symm

set_option maxHeartbeats 1000000 in
theorem hasEllipticSpectrum_of_extension
    {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom]
    (e : K ⊗[k] Additive (lieKernel G k) ≃ₗ⁅K⁆ Additive (lieKernel H K))
    (X : Additive (lieKernel G k))
    (hx : HasEllipticCentralizer (e ((1 : K) ⊗ₜ[k] X))) : HasEllipticSpectrum X := by
  have hs := hx.spectrum
  constructor
  · apply Langlands.Algebra.isSemisimple_of_baseChange (A := K)
    rw [← Lie.AdBaseChange.ad_one_tmul]
    refine (LinearEquiv.isSemisimple_iff _ _ e.toLinearEquiv ?_).mpr hs.1
    exact LinearMap.ext fun z => e.map_lie _ z
  · intro Y hY a ha
    have hcomm : ⁅e ((1 : K) ⊗ₜ[k] X), e ((1 : K) ⊗ₜ[k] Y)⁆ = 0 := by
      rw [← LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul,
        hY, tmul_zero, map_zero]
    apply (algebraMap k K).injective
    rw [map_zero]
    apply hs.2 _ hcomm
    obtain ⟨Z, hZ⟩ := ha.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := e ((1 : K) ⊗ₜ[k] Z)) ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · have hz : ⁅Y, Z⁆ = a • Z := hZ.apply_eq_smul
      rw [LieAlgebra.ad_apply, ← LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul,
        one_mul, hz, tmul_smul, ← map_smul, algebraMap_smul]
    · intro h
      have hz : (1 : K) ⊗ₜ[k] Z = 0 := e.injective (h.trans (map_zero e).symm)
      rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hz
      exact hZ.2 hz

set_option maxHeartbeats 1000000 in
theorem ellipticDescent : EllipticDescentStatement.{u} := by
  intro k K _ _ _ _ _ G _ _ H _ _ π e f hf g X hg
  unfold conjugateValue at hg
  have hx := hf _ hg
  rw [adjoint_naturality, Lie.lieKernelMapLinear_base] at hx
  let t := Lie.affineMap G π g.val⁻¹
  let a : Additive (lieKernel G K) ≃ₗ⁅K⁆ Additive (lieKernel G K) := {
    toFun := adjoint G K t
    invFun := adjoint G K t⁻¹
    left_inv := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    right_inv := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    map_add' := map_add _
    map_smul' := map_smul _
    map_lie' := fun {x y} => Lie.adjoint_lie K t x y }
  apply hasEllipticSpectrum_of_extension
    ((Lie.kernelScalarExtensionLieEquiv G K).trans (a.trans e)) X
  change HasEllipticCentralizer (e (a (Lie.kernelScalarExtensionLieEquiv G K ((1 : K) ⊗ₜ[k] X))))
  rw [Lie.kernelScalarExtensionLieEquiv_tmul, one_smul]
  exact hx

end Langlands.Endoscopy.LieGlobal
