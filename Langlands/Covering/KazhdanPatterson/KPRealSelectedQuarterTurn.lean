import Langlands.Covering.KazhdanPatterson.KPRealSelectedLocalIntegral
import Langlands.Covering.KazhdanPatterson.KPSelectedLocalContinuation

/-! # Transport of selected real continuations through opposite quarter turns -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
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
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "W" => (P).coveredFactor p
local notation "Q" => (P).coveredFactorProjection p
local notation "ι" => (W).subtype
local notation "emb" => (show E₀ →* W from kpSelectedArchimedeanEmbedding q D)
local notation "liftU" => (show upperUnipotent r ℝ →* W from kpArchimedeanUpperSplitting D hA q)
open Langlands.GeneralLinear.PositiveSpherical Langlands.Global.PrimitiveAdelicHeight
open scoped NNReal

local notation "V" => (Fin r → ℂ)
local notation "root" => (fun t : ℝ => liftU (kpRealSimpleRoot hij t))
local notation "loc" => D.localEmbedding v∞
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "heightE" => (fun (ν : V) (x : E) => borelIwasawaHeightCharacter ν (p x))

private theorem height_of_borel_involution {g : AdelicGL K r}
    (hg : g ∈ upperTriangularSubgroup r (Adeles K)) (hgg : g * g = 1)
    (ν : V) (x : AdelicGL K r) :
    borelIwasawaHeightCharacter ν (g * x) = borelIwasawaHeightCharacter ν x := by
  let b : upperTriangularSubgroup r (Adeles K) := ⟨g, hg⟩
  have he (l : Fin r) : iwasawaNorm K r l (g * x) = iwasawaNorm K r l x := by
    change iwasawaNorm K r l ((b : AdelicGL K r) * x) = _
    rw [iwasawaNorm_mul_left]
    let t := upperTriangularNorm K r l b
    have ht : t * t = 1 := by
      dsimp only [t]
      rw [← map_mul, show b * b = 1 from Subtype.ext hgg, map_one]
    have ht' : t = 1 := by
      rcases lt_trichotomy t 1 with h | h | h
      · exact (ne_of_lt ((mul_lt_mul_of_lt_of_lt h h).trans_eq (one_mul _)) ht).elim
      · exact h
      · exact (ne_of_gt ((one_mul _).symm.trans_lt (mul_lt_mul_of_lt_of_lt h h)) ht).elim
    exact congrArg (· * iwasawaNorm K r l x) ht' |>.trans (one_mul _)
  simp only [borelIwasawaHeightCharacter, he]

private theorem realSignTranslation (k b : W)
    (hk : Q k = blockRotation r i (Real.pi / 2))
    (hb : Q b = (permutation r ℝ w)⁻¹) :
    let d := k⁻¹ * b
    (∀ ν y, heightE ν (ι d * y) = heightE ν y) ∧
      ∀ t, b * root t = k * root (-t) * d := by
  intro d
  let ε : Fin r → ℝˣ := fun a => if a = j then -1 else 1
  have hd : Q d = (Iwasawa.diagonalUnits ε)⁻¹ := by
    have hperm : (permutation r ℝ w)⁻¹ = permutation r ℝ (Equiv.swap i j) := by
      simp [simpleReflection]
    rw [show d = k⁻¹ * b from rfl, map_mul, map_inv, hk, hb, hperm,
      blockRotation_quarterTurn hij.symm, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro ν y
    change borelIwasawaHeightCharacter ν (p (ι d * y)) = _
    rw [map_mul, show p (ι d) = (P).inclusion r (Q d) from
      ((P).inclusion_coveredFactorProjection p d).symm, hd]
    apply height_of_borel_involution
    · rw [map_inv, (P).inclusion_diagonalUnits]
      apply inv_mem
      exact Matrix.blockTriangular_diagonal _
    · have hε : ε * ε = 1 := by
        funext a
        by_cases ha : a = j <;> simp [ε, ha]
      rw [← map_mul, ← mul_inv_rev, ← map_mul, hε, map_one, inv_one, map_one]
  · intro t
    let X := kpRealSimpleRoot hij
    have hmat : Q d * (X t).val * (Q d)⁻¹ = (X (-t)).val := by
      rw [hd, inv_inv]
      change (Iwasawa.diagonalUnits ε)⁻¹ * PositiveSpherical.transvectionUnit i j (ne_of_succ hij) t *
        Iwasawa.diagonalUnits ε = PositiveSpherical.transvectionUnit i j (ne_of_succ hij) (-t)
      rw [mul_assoc, transvectionUnit_mul_diagonalUnits, inv_mul_cancel_left]
      simp [ε, ne_of_succ hij]
    have hmem : Q d * (X t).val * (Q d)⁻¹ ∈ upperUnipotent r ℝ := by
      rw [hmat]
      exact (X (-t)).property
    have heq : (⟨_, hmem⟩ : upperUnipotent r ℝ) = X (-t) := Subtype.ext hmat
    have hs := conj_glUpperUnipotentSplitting (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
      ((P).coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
      ((P).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
      ((P).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA)) d (X t) hmem
    change d * liftU (X t) * d⁻¹ = liftU ⟨_, hmem⟩ at hs
    rw [heq] at hs
    change b * liftU (X t) = k * liftU (X (-t)) * d
    rw [← hs, show b = k * d by dsimp only [d]; group]
    group

/-- Pull a local continuation back along a change of evaluation points and a
measure-preserving change of integration variables. -/
theorem IsKPSelectedLocalContinuation.pullback
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {B C X Y R T : Type*} [MeasurableSpace R] [MeasurableSpace T]
    {μ : Measure R} {μ' : Measure T} {z : Z → ℂ} {β : ℝ} {D₀ : ℂ → ℂ}
    {H : Z → B → ℂ} {b : X → B} {J : Z → X → R → ℂ}
    (h : IsKPSelectedLocalContinuation μ z β D₀ H b J)
    (u : C → B) (v : Y → X) (c : Y → C) (hc : ∀ y, u (c y) = b (v y))
    (e : T ≃ᵐ R) (he : MeasurePreserving e μ' μ) (J' : Z → Y → T → ℂ)
    (hJ : ∀ ν y, J' ν y = J ν (v y) ∘ e) :
    IsKPSelectedLocalContinuation μ' z β D₀ (fun ν y => H ν (u y)) c J' := by
  refine ⟨fun y => h.1 (u y), fun ν hν y => ?_⟩
  obtain ⟨hm, hi, hval⟩ := h.2 ν hν (v y)
  simp only [hJ, hc]
  refine ⟨hm.comp he.measurable, (he.integrable_comp_emb e.measurableEmbedding).mpr hi, ?_⟩
  exact hval.trans (congrArg (D₀ (z ν) * ·) (he.integral_comp' (J ν (v y))).symm)

local notation "haarS" => (fun μ => kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
local notation "evS" => (fun x : L => x v∞)
local notation "Jturn" => (fun (b : W) (f : E → ℂ) (ν : V) (x : E) (t : ℝ) =>
  let y := ι (b * root t) * x
  heightE ν y * f y)

/-- A continuation for the positive quarter turn gives one for the selected Weyl lift.
For the untwisted output, the negative quarter turn gives the reverse continuation. -/
def KPRealSelectedQuarterTurnStatement : Prop :=
  ∀ (μ : ∀ s : S, Measure (FiniteCompletion K s.val)) (a : L) (k : W),
    Q k = blockRotation r i (Real.pi / 2) → Q (emb (a v∞)) = (permutation r ℝ w)⁻¹ →
    let d := k⁻¹ * emb (a v∞)
    ∀ (β : ℝ) (D₀ D₁ : ℂ → ℂ) (f : E → ℂ) (H : V → E → ℂ),
      IsKPSelectedLocalContinuation volume gap β D₀ H id (Jturn k f) →
      let F (ν : V) (y : E₀) := H ν (ι d * loc y)
      IsKPSelectedLocalContinuation (haarS μ) gap β D₀ F evS
        (fun ν x => kpAdjacentSelectedLocalKernel D hA S ν w a x qS (f ∘ loc)) ∧
      ∀ (ν ν' : V) (H' : V → E → ℂ),
        IsKPSelectedLocalContinuation volume gap (-β) D₁ H' id
          (Jturn k⁻¹ (fun y => (heightE ν' y)⁻¹ * H ν y)) →
        IsKPSelectedLocalContinuation (haarS μ) gap (-β) D₁ (fun θ y => H' θ (loc y)) evS
          (fun θ x => kpAdjacentSelectedLocalKernel D hA S θ w a⁻¹ x qS
            (fun y => (kpLocalHeightCharacter D ν' v∞ y)⁻¹ * F ν y))

set_option maxHeartbeats 1300000 in
theorem kpRealSelectedQuarterTurn : KPRealSelectedQuarterTurnStatement D hA hv S hij := by
  intro μ a k hk ha d β D₀ D₁ f H hH F
  obtain ⟨hh, hmove⟩ := realSignTranslation D hA hv hij k (emb (a v∞)) hk ha
  obtain ⟨η, hη, hker⟩ := kpRealSelectedLocalIntegral D hA hv S hij μ
  constructor
  · let e := η.trans (MeasurableEquiv.neg ℝ)
    have he : MeasurePreserving e (haarS μ) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).comp hη
    refine hH.pullback (fun y => ι d * loc y) (fun x => ι d * loc (x v∞)) evS
      (fun _ => rfl) e he _ ?_
    intro ν x
    rw [hker ν a x (f ∘ loc) (fun y => heightE ν y * f y) (fun _ => rfl)]
    funext t
    have heq : ι (emb (a v∞) * root (η t)) * loc (x v∞) =
        ι (k * root (e t)) * (ι d * loc (x v∞)) := by
      rw [hmove, map_mul, mul_assoc]
      rfl
    exact congrArg (fun y => heightE ν y * f y) heq
  · intro ν ν' H' hH'
    refine hH'.pullback loc (fun x => loc (x v∞)) evS (fun _ => rfl) η hη _ ?_
    intro θ x
    let ψ (y : E) := heightE θ y * ((heightE ν' y)⁻¹ * H ν (ι d * y))
    refine (hker θ a⁻¹ x (fun y => (kpLocalHeightCharacter D ν' v∞ y)⁻¹ * F ν y) ψ (fun _ => rfl)).trans ?_
    funext t
    let y := ι (emb (a⁻¹ v∞) * root (η t)) * loc (x v∞)
    have heq : ι d * y = ι (k⁻¹ * root (η t)) * loc (x v∞) := by
      change ι d * (ι (emb ((a v∞)⁻¹) * root (η t)) * loc (x v∞)) = _
      rw [map_inv, ← mul_assoc, ← map_mul, ← mul_assoc d,
        show d * (emb (a v∞))⁻¹ = k⁻¹ from mul_inv_cancel_right _ _]
    change ψ y = _
    have hv' : ψ y = heightE θ (ι d * y) * ((heightE ν' (ι d * y))⁻¹ * H ν (ι d * y)) := by
      rw [hh, hh]
    rw [hv', heq]
    rfl

end Langlands.KazhdanPatterson
