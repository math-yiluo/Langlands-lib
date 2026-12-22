import Langlands.Endoscopy.Weighted.CommutingCoordinates
import Langlands.Endoscopy.Weighted.ScalarLattice
import Langlands.Endoscopy.Weighted.UnipotentHaarProof

/-! # Lattice coordinates after scalar extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open ValuativeRel CommutingPerturbation
open scoped CategoryTheory.MonObj TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (K : Type u) [Field K] [Algebra F K]
  {d : ℕ} (b : Module.Basis (Fin d) F (RationalLie.Space G))

local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (Spec.algebraMap F K)) G
local notation "κ" => kernelBaseChangeLinearEquiv F K G K

/-- Coordinates of an upper rational Lie vector in the extension of a lower basis. -/
def extendedCoordinates : RationalLie.Space (GK) ≃ₗ[K] (Fin d → K) :=
  (κ).trans ((finiteCoordinatesOfBasis G b).equiv (.of (CommRingCat.of F) K))

theorem extendedCoordinates_extension (x : RationalLie.Space G) (i : Fin d) :
    extendedCoordinates K b (rationalExtension K G x) i = algebraMap F K (b.equivFun x i) := by
  have he : (kernelScalarExtension G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x) =
      (1 : K) ⊗ₜ[F] x := by
    apply (kernelScalarExtension G K).injective
    rw [LinearEquiv.apply_symm_apply, kernelScalarExtension_tmul, one_smul]
  unfold extendedCoordinates rationalExtension
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change (b.baseChange K).equivFun
    ((kernelScalarExtension G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x)) i = _
  rw [he, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def,
    mul_one, Module.Basis.equivFun_apply]

private theorem linear_sum {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (f : V ≃ₗ[K] W) (v : Fin d → V) :
    f (∑ i, v i) = ∑ i, f (v i) := map_sum f _ _

theorem extendedCoordinates_sum (y : RationalLie.Space (GK)) :
    ∑ i, extendedCoordinates K b y i • rationalExtension K G (b i) = y := by
  apply (extendedCoordinates K b).injective
  rw [linear_sum K (extendedCoordinates K b)]
  funext j
  simp only [Finset.sum_apply, (extendedCoordinates K b).map_smul, Pi.smul_apply, extendedCoordinates_extension,
    Module.Basis.equivFun_self, apply_ite (algebraMap F K), map_one, map_zero,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable [ValuativeRel F] [ValuativeRel K] [ValuativeExtension F K]
  [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
  (B : IntegralModel ↥𝒪[F] F G)

attribute [local instance] modelAffine

/-- For a smooth model, integrality in an extended lattice basis tests
membership in the actual Lie lattice of the extended model. -/
theorem lattice_baseChange_iff (hB : B.IsSmooth)
    (hb : ∀ x, x ∈ RationalLie.lattice B ↔ ∀ i, b.equivFun x i ∈ 𝒪[F])
    (y : RationalLie.Space (GK)) :
    y ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K) ↔
      IntegralCoordinates (finiteCoordinatesOfBasis G b) ((κ) y) := by
  change _ ↔ ∀ i, extendedCoordinates K b y i ≤ᵥ 1
  constructor
  · intro hy
    refine induction_baseChange B K hB (fun z => ∀ i, extendedCoordinates K b z i ≤ᵥ 1)
      ?_ ?_ y hy
    · intro z w hz hw i
      rw [(extendedCoordinates K b).map_add, Pi.add_apply]
      exact vle_add (hz i) (hw i)
    · intro a x hx i
      rw [(extendedCoordinates K b).map_smul, Pi.smul_apply, smul_eq_mul, extendedCoordinates_extension]
      have hx' := (valuation F).vle_one_iff.mpr ((hb x).mp hx i)
      have he : algebraMap F K (b.equivFun x i) ≤ᵥ 1 := by
        simpa only [map_one] using (ValuativeExtension.vle_iff_vle (B := K) _ _).mpr hx'
      have ha : (a : K) ≤ᵥ 1 := (valuation K).vle_one_iff.mpr a.property
      simpa only [one_mul] using mul_vle_mul ha he
  · intro hy
    change (GenericLie.equiv ↥𝒪[K] (GK)).symm y ∈ (B.baseChange ↥𝒪[K] K).lieLattice
    rw [← extendedCoordinates_sum K b y]
    rw [linear_sum K (GenericLie.equiv ↥𝒪[K] (GK)).symm]
    apply Submodule.sum_mem
    intro i _
    have hbi : b i ∈ RationalLie.lattice B := by
      apply (hb _).mpr
      intro j
      rw [Module.Basis.equivFun_self]
      split
      · exact (𝒪[F]).one_mem
      · exact (𝒪[F]).zero_mem
    let a : ↥𝒪[K] := ⟨extendedCoordinates K b y i, (valuation K).vle_one_iff.mp (hy i)⟩
    rw [(GenericLie.equiv ↥𝒪[K] (GK)).symm.map_smul]
    exact (B.baseChange ↥𝒪[K] K).lieLattice.smul_mem a (rationalExtension_mem B K hbi)

end Langlands.Endoscopy.Weighted.LocalModel
