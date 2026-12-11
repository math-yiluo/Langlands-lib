import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialIntegralSplit

/-! # Length-additive composition with complementary archimedean arguments -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v z

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}
  {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "F" => archimedeanPlaceScalar K
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "X" q:max w:max => (InversionRoot w → F q)
local notation "M" q:max w:max => (Measure.pi fun _ : InversionRoot w => kpArchimedeanScalarMeasure q)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "Q" q:max => (P q).coveredFactorProjection p
local notation "arg" => kpArchimedeanLocalInversionArgument D hA

set_option quotPrecheck true

/-- An argument supported at a single place commutes with the partial inversion argument
at any set of other places. -/
theorem commute_kpPartialArchimedeanInversionArgument (s : Finset I) (w : I → W)
    (b : ∀ j : I, V j) (x : KPPartialArchimedeanInversionCoordinates s w)
    {q : I} (hq : q ∉ s) (c : V q) :
    Commute (c : E) (kpPartialArchimedeanInversionArgument D hA s w b x) := by
  rw [kpPartialArchimedeanInversionArgument, kpArchimedeanCoverProduct]
  apply Finset.noncommProd_commute
  intro j hj
  exact kpCommute_archimedeanCoveredFactors D
    (q := q) (j := j) (fun h => hq (h.symm ▸ hj)) _ _

private theorem measurePreserving_prodInterchange
    {U₁ U₂ Y Z : Type*} [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {μ₁ : Measure U₁} [SigmaFinite μ₁] {μ₂ : Measure U₂} [SigmaFinite μ₂]
    (ν : Measure Y) [SigmaFinite ν] {μZ : Measure Z} [SigmaFinite μZ]
    {φ : U₂ × U₁ → Z} (hφ : MeasurePreserving φ (μ₂.prod μ₁) μZ) :
    MeasurePreserving (fun x : (U₂ × Y) × U₁ => (φ (x.1.1, x.2), x.1.2))
      ((μ₂.prod ν).prod μ₁) (μZ.prod ν) :=
  (hφ.prod (MeasurePreserving.id ν)).comp <|
    ((measurePreserving_prodAssoc μ₂ μ₁ ν).symm MeasurableEquiv.prodAssoc).comp <|
    ((MeasurePreserving.id μ₂).prod (Measure.measurePreserving_swap (μ := ν) (ν := μ₁))).comp <|
    measurePreserving_prodAssoc μ₂ ν μ₁

/-- Transport the joint integrand through a length-additive split in a single place. The
first Weyl factor can then be integrated last, after both the second factor and the
complementary argument. -/
def KPArchimedeanLocalCompositionProductStatement : Prop :=
  ∀ (q : I) (Y : Type z) [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (w₁ w₂ : W), permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂ →
    ∀ (b₁ b₂ : V q), (Q q) b₁ = (permutation r (F q) w₁)⁻¹ →
    ∀ (rest : Y → E), (∀ (c : V q) y, Commute (c : E) (rest y)) → ∀ (f : E → ℂ) (g : E),
    let L (x : X q (w₁ * w₂) × Y) := f ((arg q (w₁ * w₂) (b₂ * b₁) x.1 : E) * (rest x.2 * g))
    let T (x : (X q w₂ × Y) × X q w₁) := f ((arg q w₂ b₂ x.1.1 : E) *
      (rest x.1.2 * ((arg q w₁ b₁ x.2 : E) * g)))
    Integrable L ((M q (w₁ * w₂)).prod ν) →
    Integrable T (((M q w₂).prod ν).prod (M q w₁)) ∧
      (∫ x, L x ∂((M q (w₁ * w₂)).prod ν)) =
        ∫ x₁, ∫ y, T (y, x₁) ∂((M q w₂).prod ν) ∂(M q w₁)

theorem kpArchimedeanLocalCompositionProduct :
    KPArchimedeanLocalCompositionProductStatement.{u, v, z} D hA := by
  intro q Y _ ν _ w₁ w₂ h b₁ b₂ hb₁ rest hrest f g L T hint
  let (w : W) : SigmaFinite (M q w) := Measure.pi.sigmaFinite _
  let Φ (x : X q w₂ × X q w₁) : X q (w₁ * w₂) := inversionCoordinates (w₁ * w₂)
    (inversionProduct h ((inversionCoordinates w₂).symm x.1) ((inversionCoordinates w₁).symm x.2))
  have hΦ : MeasurePreserving Φ ((M q w₂).prod (M q w₁)) (M q (w₁ * w₂)) :=
    inversionProduct_measurePreserving h (kpArchimedeanScalarMeasure q)
  let Ψ (x : (X q w₂ × Y) × X q w₁) : X q (w₁ * w₂) × Y := (Φ (x.1.1, x.2), x.1.2)
  have hΨ : MeasurePreserving Ψ (((M q w₂).prod ν).prod (M q w₁))
      ((M q (w₁ * w₂)).prod ν) :=
    measurePreserving_prodInterchange ν hΦ
  have harg (x : X q w₂ × X q w₁) :
      arg q (w₁ * w₂) (b₂ * b₁) (Φ x) = arg q w₂ b₂ x.1 * arg q w₁ b₁ x.2 :=
    kpCoveredLocalInversionArgument_mul
      (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : F q) ≠ 0)
      ((P q).coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
      ((P q).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
      ((P q).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))
      w₁ w₂ h b₁ b₂ hb₁ x.1 x.2
  have hpt (x : (X q w₂ × Y) × X q w₁) : L (Ψ x) = T x := by
    dsimp only [L, T, Ψ]
    rw [harg, Subgroup.coe_mul, mul_assoc, ← mul_assoc (arg q w₁ b₁ x.2 : E),
      (hrest (arg q w₁ b₁ x.2) x.1.2).eq, mul_assoc]
  have ht := (hΨ.integrable_comp_of_integrable hint).congr (ae_of_all _ hpt)
  refine ⟨ht, ?_⟩
  calc
    _ = ∫ x, L (Ψ x) ∂(((M q w₂).prod ν).prod (M q w₁)) := by
      rw [← hΨ.map_eq]
      exact integral_map hΨ.measurable.aemeasurable (by rw [hΨ.map_eq]; exact hint.aestronglyMeasurable)
    _ = ∫ x, T x ∂(((M q w₂).prod ν).prod (M q w₁)) := integral_congr_ae (ae_of_all _ hpt)
    _ = _ := integral_prod_symm T ht

end Langlands.KazhdanPatterson
