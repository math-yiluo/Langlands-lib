import Langlands.Analysis.NormalizedL2Pullback
import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.AdelicWeilPointTransport

/-! # Transport of the canonical adelic L² action along a group-scheme isomorphism -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  (e : G ≅ H)

/-- The measured quotient identification induced by a group-scheme isomorphism. -/
def canonicalQuotientIso : CanonicalQuotient F G ≃ᵐ CanonicalQuotient F H :=
  LeftCosetSpace.measurableEquivOfMulEquiv (adelicPointsIso F e)
    (canonicalRationalSubgroup F G) (canonicalRationalSubgroup F H) fun x =>
      ⟨fun hx => by
        have h := map_mem_canonicalRationalSubgroup e.symm hx
        change (adelicPointsIso F e).symm (adelicPointsIso F e x) ∈
          canonicalRationalSubgroup F G at h
        rwa [ContinuousMulEquiv.symm_apply_apply] at h,
        map_mem_canonicalRationalSubgroup e⟩

@[simp]
theorem canonicalQuotientIso_mk (g : AdelicGroupPoints F G) :
    canonicalQuotientIso e (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g) =
      LeftCosetSpace.mk (canonicalRationalSubgroup F H) (adelicPointsIso F e g) := rfl

private theorem coe_canonicalQuotientIso :
    ⇑(canonicalQuotientIso e) = canonicalQuotientMap e := by
  funext q
  induction q using Quotient.inductionOn with
  | _ g => rfl

/-- The point identification intertwines the right actions on the canonical quotients. -/
theorem canonicalQuotientIso_rightTranslate (g : AdelicGroupPoints F G)
    (q : CanonicalQuotient F G) :
    canonicalQuotientIso e (LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F G) g q) =
      LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F H) (adelicPointsIso F e g)
        (canonicalQuotientIso e q) := by
  induction q using Quotient.inductionOn with
  | _ x =>
    change canonicalQuotientIso e
      (LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F G) g
        (LeftCosetSpace.mk (canonicalRationalSubgroup F G) x)) =
      LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F H) (adelicPointsIso F e g)
        (canonicalQuotientIso e (LeftCosetSpace.mk (canonicalRationalSubgroup F G) x))
    simp only [LeftCosetSpace.rightTranslate_mk, canonicalQuotientIso_mk, map_mul]

/-- Pullback along the quotient identification with the normalization for the two Haar measures. -/
def canonicalL2Iso : Lp ℂ 2 (canonicalMeasure F H) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G) :=
  let h := (map_canonicalMeasure e).choose_spec
  NormalizedL2Pullback.isometryEquiv (canonicalQuotientIso e) _ h.1.ne'
    (by rw [coe_canonicalQuotientIso e]; exact h.2)

variable (hCST : CentralSplitTorusCharacterStatement.{0})
  (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)

/-- Normalized pullback intertwines right translations on the two canonical L² spaces. -/
theorem canonicalL2Iso_rightAction (g : AdelicGroupPoints F G)
    (f : Lp ℂ 2 (canonicalMeasure F H)) :
    canonicalL2Iso e (canonicalL2RightAction F H hCST hH (adelicPointsIso F e g) f) =
      canonicalL2RightAction F G hCST hG g (canonicalL2Iso e f) := by
  let E := canonicalQuotientIso e
  let c := (map_canonicalMeasure e).choose
  have hc : c ≠ 0 := (map_canonicalMeasure e).choose_spec.1.ne'
  have hm : (canonicalMeasure F G).map E = (c : ℝ≥0∞) • canonicalMeasure F H := by
    change (canonicalMeasure F G).map (canonicalQuotientIso e) = _
    rw [coe_canonicalQuotientIso e]
    exact (map_canonicalMeasure e).choose_spec.2
  let U := NormalizedL2Pullback.isometryEquiv E c hc hm
  let gH := adelicPointsIso F e g
  let hGinv := canonicalMeasure_rightInvariant F G hCST hG
  let hHinv := canonicalMeasure_rightInvariant F H hCST hH
  change U (rationalQuotientL2RightTranslate F H _ hHinv gH f) =
    rationalQuotientL2RightTranslate F G _ hGinv g (U f)
  apply Lp.ext
  filter_upwards [NormalizedL2Pullback.coeFn_isometryEquiv E c hc hm
      (rationalQuotientL2RightTranslate F H _ hHinv gH f),
    QuasiMeasurePreserving.ae_eq_comp (NormalizedL2Pullback.quasiMeasurePreserving E c hm)
      (coeFn_rationalQuotientL2RightTranslate F H _ hHinv gH f),
    coeFn_rationalQuotientL2RightTranslate F G _ hGinv g (U f),
    QuasiMeasurePreserving.ae_eq_comp (hGinv g).quasiMeasurePreserving
      (NormalizedL2Pullback.coeFn_isometryEquiv E c hc hm f)] with q h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₄
  rw [h₁, h₂, h₃, h₄]
  congr 2
  exact (canonicalQuotientIso_rightTranslate e g q).symm

end Langlands.Global.RestrictionSplitCentre
