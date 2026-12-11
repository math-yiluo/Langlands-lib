import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialReducedWord

/-! # Local covariance of a partial archimedean inversion integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}
  {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "I" => ArchimedeanPlaceIndex K
local notation "F" => archimedeanPlaceScalar K
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "X" q:max w:max => (InversionRoot w → F q)
local notation "M" q:max w:max => (Measure.pi fun _ : InversionRoot w => kpArchimedeanScalarMeasure q)
local notation "XA(" s ", " w ")" => KPPartialArchimedeanInversionCoordinates s w
local notation "MA(" s ", " w ")" => kpPartialArchimedeanInversionMeasure s w

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "arg" => kpArchimedeanLocalInversionArgument D hA
local notation "partialArg" => kpPartialArchimedeanInversionArgument D hA
local notation "partialInt" => kpPartialArchimedeanInversionIntegral D hA
local notation "localInt" q:max => (kpCoveredLocalIntertwiningIntegral (kpArchimedeanScalarMeasure q)
  (kpArchimedeanUpperSplitting D hA q) (V q).subtype)

set_option quotPrecheck true

/-- The selected local integral can be performed after integrating over the complementary
places. Local covariance of the selected integral also passes to the partial integral. -/
def KPPartialArchimedeanLocalCovarianceStatement : Prop :=
  ∀ (s : Finset I) (q : s) (w : I → W) (b : ∀ j : I, V j) (f : E → ℂ) (g : E),
    Integrable (fun x => f (partialArg s w b x * g)) MA(s, w) →
    partialInt s w b f g = (localInt q.val) (w q.val) (b q.val) (partialInt (s.erase q.val) w b f) g ∧
    ∀ (a : V q.val) (z : ℂ),
      Integrable (fun x => f (partialArg s w b x * ((a : E) * g))) MA(s, w) →
      (∀ y : E, (localInt q.val) (w q.val) (b q.val) f ((a : E) * y) =
        z * (localInt q.val) (w q.val) (b q.val) f y) →
      partialInt s w b f ((a : E) * g) = z * partialInt s w b f g

theorem kpPartialArchimedeanLocalCovariance : KPPartialArchimedeanLocalCovarianceStatement D hA := by
  intro s q w b f g hint
  let (j : I) (v : W) : SigmaFinite (M j v) := Measure.pi.sigmaFinite _
  let rest := partialArg (s.erase q.val) w b
  let aOne := arg q.val (w q.val) (b q.val)
  have hcomm (a : V q.val) (y : XA(s.erase q.val, w)) : Commute (a : E) (rest y) :=
    commute_kpPartialArchimedeanInversionArgument D hA _ _ _ y (Finset.notMem_erase _ _) a
  refine ⟨?_, ?_⟩
  · have hs := kpPartialArchimedeanInversionIntegral_split_congr D hA s q w w b b
      (w q.val) (b q.val) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) f g
    rw [hs.2, integral_prod _ (hs.1.mp hint)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_)
    change f ((aOne x : E) * (rest y * g)) = f (rest y * ((aOne x : E) * g))
    rw [← mul_assoc, (hcomm (aOne x) y).eq, mul_assoc]
  · intro a z hint' hcov
    have hs := kpPartialArchimedeanInversionIntegralSplit D hA s w q b f g hint
    have hs' := kpPartialArchimedeanInversionIntegralSplit D hA s w q b f ((a : E) * g) hint'
    rw [hs'.2, hs.2, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change (localInt q.val) (w q.val) (b q.val) f (rest y * ((a : E) * g)) =
      z * (localInt q.val) (w q.val) (b q.val) f (rest y * g)
    rw [← mul_assoc, (hcomm a y).symm.eq, mul_assoc, hcov]

/-- Integrating at other places preserves a scalar transformation law at an omitted place. -/
theorem kpPartialArchimedeanInversionIntegral_of_localCovariance (s : Finset I)
    {q : I} (hq : q ∉ s) (w : I → W) (b : ∀ j : I, V j)
    (f : E → ℂ) (a : V q) (z : ℂ) (h : ∀ y, f ((a : E) * y) = z * f y) (g : E) :
    partialInt s w b f ((a : E) * g) = z * partialInt s w b f g := by
  simp only [kpPartialArchimedeanInversionIntegral, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change f (partialArg s w b x * ((a : E) * g)) = z * f (partialArg s w b x * g)
  rw [← mul_assoc, (commute_kpPartialArchimedeanInversionArgument D hA s w b x hq a).symm.eq,
    mul_assoc, h]

end Langlands.KazhdanPatterson
