import Langlands.Endoscopy.LieKernel.OrdinaryMatchedCharts
import Langlands.Endoscopy.LieTrace.CartanChart
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Lie.GaloisFixedDescent

/-! # Descent of the geometric isomorphism of matching centralizers -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrdinaryRational

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieTrace StableToralClassProof
open Langlands.LinearAlgebra.RootDatumTranspose
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- For a regular vector there is at most one Weyl correction of a given Galois action. -/
theorem unique_weyl [CharZero F] [LocallyOfFiniteType S.X.hom] (d : GaloisPinningData F K S)
    {v : lieKernel d.toSplitPinning.torus.toGrp K}
    (hv : ∀ i, coord v (d.toSplitPinning.rootDatum.root i) ≠ 0) (σ : K ≃ₐ[F] K)
    (w w' : d.toSplitPinning.rootDatum.weylGroup)
    (h : ∀ χ, coord v (w.val.weightEquiv ((d.galoisAction σ).weightEquiv χ)) =
      coord v (w'.val.weightEquiv ((d.galoisAction σ).weightEquiv χ))) : w = w' := by
  classical
  let p := d.toSplitPinning
  obtain ⟨I, _, ⟨e⟩⟩ := p.isSplitTorus
  let eT : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    CommGroupScheme.isoOfGroupIso e
  let eX : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr eT).trans (splitTorus.characterLatticeEquiv K I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice p.torus) := Module.Free.of_equiv eX.symm
  let : Module.Finite ℤ (characterLattice p.torus) := Module.Finite.equiv eX.symm
  apply mul_inv_eq_one.mp
  apply GeometricLie.weyl_eq_one_of_root_values p.rootDatum (RegularCartan.weyl_unit d)
    (ToralCoordinates.coord v) hv (w * w'⁻¹)
  intro χ
  obtain ⟨ξ, rfl⟩ := w'.val.weightEquiv.surjective χ
  obtain ⟨χ, rfl⟩ := (d.galoisAction σ).weightEquiv.surjective ξ
  change coord v ((w * w'⁻¹) • (w' • ((d.galoisAction σ).weightEquiv χ))) = _
  rw [mul_smul, inv_smul_smul]
  exact h χ

/-- Extension of scalars detects equality of the rational tangent coordinates. -/
theorem point_of_geometric {y : Space H} {z : Space S} (Y : RegularChart y) (Z : RegularChart z)
    (b : Y.T ⟶ Z.T)
    (hp : targetMap (CommGroupScheme.groupHom ((CBC).map b)) K (Y.geometricPoint K) =
      Z.geometricPoint K) : targetMap (CommGroupScheme.groupHom b) F Y.t = Z.t := by
  have := Y.isAffineHom
  have := Z.isAffineHom
  have : Smooth Z.T.toGrp.X.hom := Z.maximal.1.smooth
  apply Additive.ofMul.injective
  apply Lie.lieKernelMapLinear_base_injective F K Z.T.toGrp
  apply (kernelBaseChangeLinearEquiv F K Z.T.toGrp K).symm.injective
  exact (baseChange_targetMapLinear (K := K) (CommGroupScheme.groupHom b)
    (Additive.ofMul Y.t)).trans (congrArg Additive.ofMul hp)

/-- Descend the geometric isomorphism using the full Galois group of the closure. -/
theorem descend_iso [IsGalois F K] [IsSepClosure F K] {y : Space H} {z : Space S}
    (Y : RegularChart y) (Z : RegularChart z) (b : (CBC).obj Y.T ≅ (CBC).obj Z.T)
    (he : ∀ (σ : K ≃ₐ[F] K) (χ : characterLattice ((CBC).obj Z.T)),
      characterLattice.galoisRepresentation F K Y.T σ (b.hom ≫ χ) =
        b.hom ≫ characterLattice.galoisRepresentation F K Z.T σ χ) :
    ∃ a : Y.T ≅ Z.T, (CBC).map a.hom = b.hom := by
  have := Y.isAffineHom
  have := Z.isAffineHom
  let f : (BC).obj Y.T.toGrp ≅ (BC).obj Z.T.toGrp := torusGroupIso b
  have ht := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K)
    Z.T Z.maximal.1
  have hf (σ : K ≃ₐ[F] K) : descentConjugate (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) f.hom = f.hom :=
    congrArg CommGroupScheme.groupHom (galoisHomTransport_eq ht b.hom he σ)
  have hc (σ : K ≃ₐ[F] K) := (descentConjugate_eq_iff _ _ _ f.hom).mp (hf σ)
  let a := Descent.GaloisHom.iso f.hom hc
  exact ⟨CommGroupScheme.isoOfGroupIso a,
    congrArg Additive.ofMul (Descent.GaloisHom.baseChange_iso_hom f.hom hc)⟩

namespace MatchedCharts

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {z : Space S} (D : MatchedCharts C y z)

/-- Freeness of the target Weyl action forces the two chart actions to agree. -/
theorem equivariant [CharZero F] [IsAlgClosed K] [IsSepClosure F K]
    (hS : IsConnectedReductive S) (hl : LiftsAction C)
    (σ : K ≃ₐ[F] K) (χ : characterLattice ((CBC).obj D.Z.R.T)) :
    characterLattice.galoisRepresentation F K D.Y.R.T σ (D.geometricIso.hom ≫ χ) =
      D.geometricIso.hom ≫ characterLattice.galoisRepresentation F K D.Z.R.T σ χ := by
  obtain ⟨u, hu, hU⟩ := D.Y.weyl_eval σ
  obtain ⟨w, hw, hW⟩ := D.Z.weyl_eval σ
  obtain ⟨r, hr⟩ := hl σ u
  have hrw : r = w := by
    apply unique_weyl C.pinS (v := targetMap (CommGroupScheme.groupHom D.a.hom) K D.v)
      (D.Z.regular hS) σ
    intro ξ
    rw [hW, coord_map D.ha, coord_map D.ha, hr, hU]
  subst r
  let ξ : characterLattice C.pinS.toSplitPinning.torus := D.Z.e.hom ≫ χ
  have hχ : χ = D.Z.e.inv ≫ ξ := by simp [ξ]
  rw [hχ, D.pullback, hu, hw, D.pullback, hr]

/-- The descended isomorphism is admissible and takes the specified rational vector
in the source torus to the specified rational vector in the target torus. -/
theorem to_image (b : D.Y.R.T ≅ D.Z.R.T) (hb : (CBC).map b.hom = D.geometricIso.hom) :
    Nonempty (C.ImageAt y z) := by
  have hcomp : D.Y.e.hom ≫ (CBC).map b.hom = D.a.hom ≫ D.Z.e.hom := by
    rw [hb]
    simp [geometricIso]
  refine ⟨⟨D.Y.R, D.Z.R, b, ⟨D.Z.g, D.Z.e, D.Y.g, D.Y.e, D.Z.conj, D.Y.conj, ?_⟩, ?_⟩⟩
  · intro t
    change t ≫ D.Y.e.hom ≫ (CBC).map b.hom = C.ell t ≫ D.Z.e.hom
    rw [hcomp, ← Category.assoc, D.ha]
  · apply point_of_geometric (K := K) D.Y.R D.Z.R b.hom
    rw [← D.Y.point, ← targetMap_comp_apply]
    change targetMap (CommGroupScheme.groupHom (D.Y.e.hom ≫ (CBC).map b.hom)) K _ = _
    rw [hcomp]
    change targetMap (CommGroupScheme.groupHom D.a.hom ≫ CommGroupScheme.groupHom D.Z.e.hom)
      K _ = _
    rw [targetMap_comp_apply, D.Z.point]

include D in
theorem image [CharZero F] [IsAlgClosed K] [IsSepClosure F K] [IsGalois F K]
    (hS : IsConnectedReductive S) (hl : LiftsAction C) : Nonempty (C.ImageAt y z) := by
  obtain ⟨b, hb⟩ := descend_iso D.Y.R D.Z.R D.geometricIso (D.equivariant hS hl)
  exact D.to_image b hb

end MatchedCharts
end Langlands.Endoscopy.LieKernel.OrdinaryRational
