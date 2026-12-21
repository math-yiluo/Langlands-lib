import Langlands.Endoscopy.Weighted.FacetInheritedParabolic
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Langlands.GroupScheme.Rational.RootPartnerCharacterSeparation
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Restricting a rational character in a facet chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

namespace Chart

theorem character_ext {L : Type u} [Field L] [Infinite L]
    {T : CommGroupScheme (Spec (CommRingCat.of L))} (ht : IsSplitTorus T.toGrp)
    {χ ψ : characterLattice T} (h : ∀ z : Lie.AffinePoints T.toGrp L,
      Lie.characterValue χ z = Lie.characterValue ψ z) : χ = ψ := by
  let _ := GaloisCocharacterDescent.faithful_algebraPullback L L
  apply characterLattice.baseChange_injective (algebraBaseMap L L) T
  apply RootPartnerFields.character_ext_of_rational_values L L (ht.baseChange (algebraBaseMap L L))
  intro z
  rw [Lie.characterValue_baseChange, Lie.characterValue_baseChange, h]

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P) {M : Chart S P}

local notation "K" => SeparableClosure F

theorem character_point (χ : rationalCharacters C.G)
    (z : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    Lie.characterValue (C.L.weight (LeviHeight.restrict C.p C.L χ)) z =
      Lie.characterValue (𝟙 (Gm (Spec (CommRingCat.of F)))) (C.point z ≫ χ.toMul.hom.hom) := by
  rw [LeviHeightProof.weight_restrict, Lie.characterValue_baseChange]
  unfold point
  change _ = Lie.characterValue _ ((C.g *
    Lie.affineBaseChangeEquiv F K C.G K
      (z ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map C.p.inclusion).hom.hom) *
      C.g⁻¹) ≫ χ.toMul.hom.hom)
  rw [Lie.affineBaseChangeEquiv_target, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
    mul_comm (C.g ≫ χ.toMul.hom.hom), mul_assoc, mul_inv_cancel, mul_one, Category.assoc]
  unfold Lie.characterValue
  have hid : (CommGroupScheme.groupHom (𝟙 (Gm (Spec (CommRingCat.of F))))).hom.hom =
      𝟙 _ := rfl
  rw [hid, Category.comp_id]
  rfl

variable {C}

theorem Restricts.character {h : S ⊆ R} {j : M.G ⟶ C.G}
    (s : C.Restricts M h j) (χ : rationalCharacters C.G) :
    LeviHeight.restrict M.p M.L (characterRestrict j χ) = LeviHeight.restrict C.p C.L χ := by
  apply C.L.weight.injective
  apply character_ext C.p.isSplitTorus
  intro z
  obtain ⟨w, hw, he⟩ := s.torus z
  rw [← he, M.character_point, C.character_point, ← hw, Category.assoc]
  rfl

variable (C)

theorem reflection_character (a : R) (χ : rationalCharacters C.G) :
    D.datum.reflection a (LeviHeight.restrict C.p C.L χ) =
      LeviHeight.restrict C.p C.L χ := by
  rw [RootPairing.reflection_apply]
  have h : D.datum.coroot' a (LeviHeight.restrict C.p C.L χ) = 0 :=
    LeviHeight.restrict_coroot C.p C.L χ a.property
  rw [h, zero_smul, sub_zero]

end Chart
end Langlands.Endoscopy.Weighted.Facet
