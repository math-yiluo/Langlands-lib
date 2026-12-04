import Langlands.Global.AdelicFullRationalQuotientProduct
import Langlands.Global.LeftCosetCompactFactorUnfolding

/-! # Integration of a pairing along norm-one Levi fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.PositiveRealTorus

open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
  (hi : Function.Injective (characterRestrict a)) [(characterRestrict a).range.FiniteIndex]
  (I : Type) [Fintype I] (eA : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral a)

local notation "Γ" => rationalSubgroup F M
local notation "μΓ" => LeftCosetSpace.discreteQuotientMeasure Γ (isDiscrete_rationalSubgroup F M)
local notation "Mₐ" => AdelicGroupPoints F M
local notation "M₁" => normOneSubgroup F M
local notation "pos" => positivePointMap F M A a

omit [LocallyOfFiniteType M.X.hom] in
private theorem rationalQuotientDecomposition_out_mul
    {f : Mₐ → ℂ} (hf : ∀ d ∈ Γ, ∀ m, f (d * m) = f m)
    (b : intrinsicSubgroup F A) (q : NormOneRationalQuotient F M) :
    f ((rationalQuotientDecomposition F M A a hi I eA hc) (b, q)).out =
      f (pos b * (q.out : M₁)) := by
  have h := rationalQuotientDecomposition_mk F M A a hi I eA hc b q.out
  rw [show LeftCosetSpace.mk (rationalNormOneSubgroup F M) q.out = q from Quotient.out_eq q] at h
  rw [h, LeftCosetSpace.out_mk_of_invariant Γ f hf]

include hi eA hc in
/-- Two integrable functions on the full Levi quotient have equal integrals if their integrals
over the norm-one rational quotient agree at each value of the remaining coordinates. -/
theorem integral_prod_rationalQuotient_eq_of_fibres {X : Type} [MeasurableSpace X]
    (κ : Measure X) [SFinite κ] (μM : Measure Mₐ) [μM.IsHaarMeasure]
    {f g : X → Mₐ → ℂ}
    (hfΓ : ∀ x d, d ∈ Γ → ∀ m, f x (d * m) = f x m)
    (hgΓ : ∀ x d, d ∈ Γ → ∀ m, g x (d * m) = g x m)
    (hf : Integrable (fun z : X × RationalQuotient F M => f z.1 z.2.out) (κ.prod (μΓ μM)))
    (hg : Integrable (fun z : X × RationalQuotient F M => g z.1 z.2.out) (κ.prod (μΓ μM)))
    (hfg : ∀ (x : X) (b : intrinsicSubgroup F A),
      ∫ q : NormOneRationalQuotient F M, f x (pos b * (q.out : M₁))
          ∂normOneRationalQuotientHaarMeasure F M =
        ∫ q : NormOneRationalQuotient F M, g x (pos b * (q.out : M₁))
          ∂normOneRationalQuotientHaarMeasure F M) :
    ∫ z : X × RationalQuotient F M, f z.1 z.2.out ∂(κ.prod (μΓ μM)) =
      ∫ z : X × RationalQuotient F M, g z.1 z.2.out ∂(κ.prod (μΓ μM)) := by
  let c : ℝ≥0∞ := (Measure.haarScalarFactor μM Measure.haar : ℝ≥0)
  have hμ : μM = c • (Measure.haar : Measure Mₐ) := by
    rw [show c • (Measure.haar : Measure Mₐ) =
      Measure.haarScalarFactor μM Measure.haar • (Measure.haar : Measure Mₐ) from rfl]
    exact Measure.isMulLeftInvariant_eq_smul μM Measure.haar
  have hμΓ : μΓ μM = c • rationalQuotientHaarMeasure F M := by
    rw [hμ]
    exact LeftCosetSpace.quotientMeasure_smul Γ _ _ c
  let νA := normalizedPositiveHaarMeasure F M A a hi I eA hc
  let ν₁ := normOneRationalQuotientHaarMeasure F M
  let E := rationalQuotientDecomposition F M A a hi I eA hc
  let : SigmaFinite νA := normalizedPositiveHaarMeasure_sigmaFinite F M A a hi I eA hc
  let : IsLocallyFiniteMeasure ν₁ := normOneRationalQuotientHaarMeasure_isLocallyFiniteMeasure F M
  let : SFinite (c • νA) := inferInstance
  have hE : MeasurePreserving E ((c • νA).prod ν₁) (μΓ μM) := by
    have h := measurePreserving_rationalQuotientDecomposition F M A a hi I eA hc
    refine ⟨h.measurable, ?_⟩
    rw [Measure.prod_smul_left, Measure.map_smul c h.measurable.aemeasurable, h.map_eq, hμΓ]
  let H : (X × intrinsicSubgroup F A) × NormOneRationalQuotient F M →
      X × RationalQuotient F M := Prod.map (id : X → X) E ∘ MeasurableEquiv.prodAssoc
  have hH : MeasurePreserving H ((κ.prod (c • νA)).prod ν₁) (κ.prod (μΓ μM)) :=
    ((MeasurePreserving.id κ).prod hE).comp (measurePreserving_prodAssoc κ (c • νA) ν₁)
  have hsplit (v : X → Mₐ → ℂ) (hvΓ : ∀ x d, d ∈ Γ → ∀ m, v x (d * m) = v x m)
      (hv : Integrable (fun z : X × RationalQuotient F M => v z.1 z.2.out) (κ.prod (μΓ μM))) :
      ∫ z : X × RationalQuotient F M, v z.1 z.2.out ∂(κ.prod (μΓ μM)) =
        ∫ y : X × intrinsicSubgroup F A, ∫ q : NormOneRationalQuotient F M,
          v y.1 (pos y.2 * (q.out : M₁)) ∂ν₁ ∂(κ.prod (c • νA)) := by
    rw [← hH.map_eq, integral_map hH.measurable.aemeasurable (hH.map_eq ▸ hv.aestronglyMeasurable)]
    have hvH : Integrable (fun z => v (H z).1 (H z).2.out) ((κ.prod (c • νA)).prod ν₁) :=
      (hH.integrable_comp hv.aestronglyMeasurable).mpr hv
    rw [integral_prod _ hvH]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    exact rationalQuotientDecomposition_out_mul a hi I eA hc (hvΓ y.1) y.2 q
  rw [hsplit f hfΓ hf, hsplit g hgΓ hg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => hfg y.1 y.2)

end Langlands.Global.PositiveRealTorus
