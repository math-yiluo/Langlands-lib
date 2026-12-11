import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialIntertwiningComposition

/-! # Changing one Weyl element in a partial archimedean integral -/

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

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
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
local notation "Q" q:max => (P q).coveredFactorProjection p
local notation "arg" => kpArchimedeanLocalInversionArgument D hA
local notation "partialArg" => kpPartialArchimedeanInversionArgument D hA
local notation "partialInt" => kpPartialArchimedeanInversionIntegral D hA

set_option quotPrecheck true

private def archimedeanInversionCoordinatesCongr (q : I) {w w' : W} (h : w = w') :
    X q w ≃ᵐ X q w' := by
  subst w'
  exact MeasurableEquiv.refl _

omit [NumberField K] in
private theorem measurePreserving_archimedeanInversionCoordinatesCongr (q : I) {w w' : W}
    (h : w = w') : MeasurePreserving (archimedeanInversionCoordinatesCongr q h) (M q w) (M q w') := by
  subst w'
  exact MeasurePreserving.id _

private theorem archimedeanLocalArgument_congr (q : I) {w w' : W} (hw : w = w')
    {b b' : V q} (hb : b = b') (x : X q w) :
    arg q w b x = arg q w' b' (archimedeanInversionCoordinatesCongr q hw x) := by
  subst w' b'
  rfl

private def partialCoordinatesCongr (s : Finset I) {w w' : I → W} (hw : ∀ q ∈ s, w q = w' q) :
    XA(s, w) ≃ᵐ XA(s, w') := MeasurableEquiv.piCongrRight fun q =>
  archimedeanInversionCoordinatesCongr q.val (hw q.val q.property)

omit [NumberField K] in
private theorem measurePreserving_partialCoordinatesCongr (s : Finset I) {w w' : I → W}
    (hw : ∀ q ∈ s, w q = w' q) :
    MeasurePreserving (partialCoordinatesCongr s hw) MA(s, w) MA(s, w') := by
  let (q : s) : SigmaFinite (M q.val (w' q.val)) := Measure.pi.sigmaFinite _
  exact measurePreserving_pi _ _ fun q =>
    measurePreserving_archimedeanInversionCoordinatesCongr q.val (hw q.val q.property)

private theorem partialArgument_congr (s : Finset I) {w w' : I → W} (hw : ∀ q ∈ s, w q = w' q)
    {b b' : ∀ q : I, V q} (hb : ∀ q ∈ s, b q = b' q) (x : XA(s, w)) :
    partialArg s w b x = partialArg s w' b' (partialCoordinatesCongr s hw x) := by
  simp only [kpPartialArchimedeanInversionArgument, kpArchimedeanCoverProduct]
  apply Finset.noncommProd_congr rfl
  intro q hq
  simp only [dite_eq_left hq]
  exact congrArg Subtype.val (archimedeanLocalArgument_congr D hA q (hw q hq) (hb q hq) (x ⟨q, hq⟩))

/-- Split the partial integral while identifying equal Weyl and lift data on the complement. -/
theorem kpPartialArchimedeanInversionIntegral_split_congr (s : Finset I) (q : s)
    (w w' : I → W) (b b' : ∀ j : I, V j) (wq : W) (bq : V q.val)
    (hwq : w q.val = wq) (hbq : b q.val = bq)
    (hw : ∀ j ∈ s.erase q.val, w j = w' j) (hb : ∀ j ∈ s.erase q.val, b j = b' j)
    (f : E → ℂ) (g : E) :
    let L (x : XA(s, w)) := f (partialArg s w b x * g)
    let T (x : X q.val wq × XA(s.erase q.val, w')) := f ((arg q.val wq bq x.1 : E) *
      (partialArg (s.erase q.val) w' b' x.2 * g))
    (Integrable L MA(s, w) ↔ Integrable T ((M q.val wq).prod MA(s.erase q.val, w'))) ∧
      partialInt s w b f g = ∫ x, T x ∂((M q.val wq).prod MA(s.erase q.val, w')) := by
  intro L T
  let e₁ := archimedeanInversionCoordinatesCongr q.val hwq
  let e₂ := partialCoordinatesCongr (s.erase q.val) hw
  let split := kpPartialArchimedeanSplit s w q
  let e := split.trans (e₁.prodCongr e₂)
  let (z : W) : SigmaFinite (M q.val z) := Measure.pi.sigmaFinite _
  have he : MeasurePreserving e MA(s, w) ((M q.val wq).prod MA(s.erase q.val, w')) :=
    ((measurePreserving_archimedeanInversionCoordinatesCongr q.val hwq).prod
      (measurePreserving_partialCoordinatesCongr (s.erase q.val) hw)).comp
        (measurePreserving_kpPartialArchimedeanSplit s w q)
  have hpt (x : XA(s, w)) : L x = T (e x) := by
    change f (partialArg s w b x * g) = f ((arg q.val wq bq (e₁ (split x).1) : E) *
      (partialArg (s.erase q.val) w' b' (e₂ (split x).2) * g))
    rw [kpPartialArchimedeanInversionArgument_split D hA s w q b, mul_assoc,
      kpPartialArchimedeanSplit_fst,
      archimedeanLocalArgument_congr D hA q.val hwq hbq (x q),
      partialArgument_congr D hA (s.erase q.val) hw hb (split x).2]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · exact (he.integrable_comp_emb e.measurableEmbedding).mp (h.congr (ae_of_all _ hpt))
  · exact ((he.integrable_comp_emb e.measurableEmbedding).mpr h).congr (ae_of_all _ fun x => (hpt x).symm)
  · exact (integral_congr_ae (ae_of_all _ hpt)).trans (he.integral_comp' T)

/-- For a length-additive decomposition at one place, perform the shorter partial integral
first and the remaining local factor last. -/
def KPPartialArchimedeanReducedWordStatement : Prop :=
  ∀ (s : Finset I) (q : s) (w w' : I → W) (b b' : ∀ j : I, V j) (w₁ w₂ : W),
    permutationInversionCount r (w₁ * w₂) = permutationInversionCount r w₁ + permutationInversionCount r w₂ →
    ∀ (b₁ b₂ : V q.val), (Q q.val) b₁ = (permutation r (F q.val) w₁)⁻¹ →
    w q.val = w₁ * w₂ → b q.val = b₂ * b₁ → w' q.val = w₂ → b' q.val = b₂ →
    (∀ j ∈ s.erase q.val, w' j = w j) → (∀ j ∈ s.erase q.val, b' j = b j) →
    ∀ (f : E → ℂ) (g : E), Integrable (fun x => f (partialArg s w b x * g)) MA(s, w) →
    let rest := partialArg (s.erase q.val) w b
    let T (x : (X q.val w₂ × XA(s.erase q.val, w)) × X q.val w₁) :=
      f ((arg q.val w₂ b₂ x.1.1 : E) * (rest x.1.2 * ((arg q.val w₁ b₁ x.2 : E) * g)))
    Integrable T (((M q.val w₂).prod MA(s.erase q.val, w)).prod (M q.val w₁)) ∧
      partialInt s w b f g = kpCoveredLocalIntertwiningIntegral (kpArchimedeanScalarMeasure q.val)
        (kpArchimedeanUpperSplitting D hA q.val) (V q.val).subtype w₁ b₁ (partialInt s w' b' f) g

theorem kpPartialArchimedeanReducedWord : KPPartialArchimedeanReducedWordStatement D hA := by
  intro s q w w' b b' w₁ w₂ h b₁ b₂ hb₁ hwq hbq hwq' hbq' hw hb f g hint rest T
  have hLong := kpPartialArchimedeanInversionIntegral_split_congr D hA s q w w b b
    (w₁ * w₂) (b₂ * b₁) hwq hbq (fun _ _ => rfl) (fun _ _ => rfl) f g
  have hcomp := kpArchimedeanLocalCompositionProduct D hA q.val (XA(s.erase q.val, w))
    MA(s.erase q.val, w) w₁ w₂ h b₁ b₂ hb₁ rest
    (fun c y => commute_kpPartialArchimedeanInversionArgument D hA _ _ _ y (Finset.notMem_erase _ _) c)
    f g (hLong.1.mp hint)
  refine ⟨hcomp.1, hLong.2.trans (hcomp.2.trans ?_)⟩
  apply integral_congr_ae
  exact ae_of_all _ fun x => (kpPartialArchimedeanInversionIntegral_split_congr D hA s q w' w b' b
    w₂ b₂ hwq' hbq' hw hb f ((arg q.val w₁ b₁ x : E) * g)).2.symm

end Langlands.KazhdanPatterson
