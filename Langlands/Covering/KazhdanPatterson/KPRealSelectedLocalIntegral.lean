import Langlands.Covering.KazhdanPatterson.KPArchimedeanSelectedLocalIntegral
import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnIntertwining

/-! # The real selected intertwining kernel in the scalar coordinate -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Archimedean.RealBlockRotation
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open NormalizedTwoCocycle.Extension (inl sectionMap)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)
  {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsReal) (S : Finset (FinitePlace K))
  {i j : Fin (m + 1)} (hij : i.val + 1 = j.val)

private local instance (s : FinitePlace K) : MeasurableSpace (FiniteCompletion K s) := borel _
private local instance (s : NumberField.InfinitePlace K) : MeasurableSpace s.Completion := borel _

local notation "r" => (m + 1)
local notation "E" => D.cocycle.Extension
local notation "L" => D.RestrictedLocalCovers
local notation "p" => kpNumberFieldAdelicProjection D
local notation "w" => simpleReflection i j
local notation "q" => (Sum.inl ⟨v₀, hv⟩ : ArchimedeanPlaceIndex K)
local notation "qS" => kpSelectedInfiniteCoverPlace S v₀
local notation "v∞" => (Sum.inr v₀ : KTheory.NumberFieldPlace K)
local notation "E₀" => (D.localCocycle v∞).Extension
local notation "P" => kpArchimedeanPlaceModel q
local notation "W" => (P).coveredFactor p
local notation "Q" => (P).coveredFactorProjection p
local notation "ι" => (W).subtype
local notation "emb" => kpSelectedArchimedeanEmbedding q D
local notation "liftU" => kpArchimedeanUpperSplitting D hA q

/-- The selected real local cover identifies with the subgroup supported over that
real place. -/
def kpRealSelectedCoverEquiv : E₀ ≃* W := by
  refine MulEquiv.ofBijective emb ⟨?_, ?_⟩
  · intro x y he
    exact D.localEmbedding_injective v∞ (congrArg Subtype.val he)
  · intro x
    let e := (P).ringEquiv
    let y : E₀ := sectionMap (D.localCocycle v∞)
      (Matrix.GeneralLinearGroup.map e.symm.toRingHom (Q x))
    have hy : Q (emb y) = Q x := by
      rw [projection_kpSelectedArchimedeanEmbedding]
      change Matrix.GeneralLinearGroup.map e.toRingHom
        (Matrix.GeneralLinearGroup.map e.symm.toRingHom (Q x)) = _
      apply Units.ext
      ext a b
      exact e.apply_symm_apply _
    let z := x * (emb y)⁻¹
    have hz : p (z : E) = 1 := by
      rw [← (P).inclusion_coveredFactorProjection p, show Q z = 1 from by
        rw [show z = x * (emb y)⁻¹ from rfl, map_mul, map_inv, hy, mul_inv_cancel], map_one]
    have hcoef := (kpNumberFieldAdelicProjection_eq_one_iff D (z : E)).mp hz
    refine ⟨inl (D.localCocycle v∞) (z : E).left * y, Subtype.ext ?_⟩
    change D.localEmbedding v∞ _ = (x : E)
    rw [map_mul, D.localEmbedding_inl, ← hcoef]
    exact inv_mul_cancel_right (x : E) (D.localEmbedding v∞ y)

/-- In the single real inversion coordinate the selected weighted kernel is the
covered scalar kernel. The scalar coordinate preserves the selected Haar measure. -/
def KPRealSelectedLocalIntegralStatement : Prop :=
  ∀ (μ : ∀ s : S, Measure (FiniteCompletion K s.val)),
    ∃ η : KPSelectedProductCompletion S (kpSelectedCoverIndex S qS) ≃ᵐ ℝ,
      MeasurePreserving η (kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS)) volume ∧
      ∀ (ν : Fin r → ℂ) (a x : L) (φ : E₀ → ℂ) (ψ : E → ℂ),
        (∀ y, kpLocalHeightCharacter D ν v∞ y * φ y = ψ (D.localEmbedding v∞ y)) →
        kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ =
          (fun t => ψ (ι (emb (a v∞) * liftU (kpRealSimpleRoot hij t)) *
            D.localEmbedding v∞ (x v∞))) ∘ η

set_option maxHeartbeats 850000 in
theorem kpRealSelectedLocalIntegral : KPRealSelectedLocalIntegralStatement D hA hv S hij := by
  intro μ
  let : Unique (InversionRoot w) := PositiveSpherical.simpleRootUnique hij
  let e := kpSelectedArchimedeanInversionEquiv S q hij
  let a₀ := MeasurableEquiv.funUnique (InversionRoot w) ℝ
  obtain ⟨he, hker⟩ := kpArchimedeanSelectedLocalIntegral S q hij D hA μ
  have ha₀ : MeasurePreserving a₀ (Measure.pi fun _ : InversionRoot w => (volume : Measure ℝ)) volume := by
    convert measurePreserving_funUnique (volume : Measure ℝ) (InversionRoot w)
  refine ⟨e.trans a₀, ha₀.comp he, fun ν a x φ ψ hψ => (hker ν a x φ ψ hψ).trans ?_⟩
  funext u
  let t := e u
  change kpCoveredLocalIntertwiningIntegrand liftU ι w (emb (a v∞)) ψ
    (D.localEmbedding v∞ (x v∞)) t = _
  unfold kpCoveredLocalIntertwiningIntegrand
  have hu : (⟨((inversionCoordinates (F := ℝ) w).symm t).val,
      inversionUnipotent_le_upperUnipotent _ ((inversionCoordinates (F := ℝ) w).symm t).property⟩ :
      upperUnipotent r ℝ) = kpRealSimpleRoot hij (a₀ t) := by
    apply Subtype.ext
    exact inversionCoordinates_symm_simpleReflection hij t
  exact congrArg (fun u₀ => ψ (ι (emb (a v∞) * liftU u₀) * D.localEmbedding v∞ (x v∞))) hu

end Langlands.KazhdanPatterson
