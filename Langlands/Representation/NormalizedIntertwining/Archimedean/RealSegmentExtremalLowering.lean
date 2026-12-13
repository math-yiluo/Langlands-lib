import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerLowering
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerExclusion

/-! # Lowering the shifted translation tensor to the extremal line -/

set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p m r s k : ℕ} (B : BlockShape n)
  (E : RealSegmentStringIndex r s ≃ (Fin n ⊕ Fin k))

/-- Along a string, each ordered pair lies in the same block in reverse
order, or both positions are padding. -/
def StringReversesBlock {l : ℕ} (f : Fin l → RealSegmentStringIndex r s) : Prop :=
  ∀ i j, i ≤ j →
    (∃ (a : Fin B.length) (u v : Fin (B.size a)), v ≤ u ∧
      E (f i) = Sum.inl (B.index a u) ∧ E (f j) = Sum.inl (B.index a v)) ∨
    ∃ b b', E (f i) = Sum.inr b ∧ E (f j) = Sum.inr b'

private theorem weight_antitone {l : ℕ} {f : Fin l → RealSegmentStringIndex r s}
    (hf : StringReversesBlock B E f) (v : TranslationTensorIndex n p m)
    (hv : ∀ a, Monotone fun j => translationIndexWeight v (B.index a j)) :
    Antitone (realSegmentStringWeight E v ∘ f) := by
  intro i j hij
  rcases hf i j hij with ⟨a, u, w, h, hi, hj⟩ | ⟨b, b', hi, hj⟩
  · simpa only [Function.comp_apply, realSegmentStringWeight, hi, hj, Sum.elim_inl] using hv a h
  · simp only [Function.comp_apply, realSegmentStringWeight, hi, hj, Sum.elim_inr,
      Pi.zero_apply, le_refl]

variable (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "H" => realSegmentTranslationHeightAtLeast (p := p) (m := m) e
local notation "π" => translationScalarTwist (ModuleRep.lieAction F) (α.comp Q.projection)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "χ" => (fun v : TranslationTensorIndex n p m =>
  realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v))

/-- Iteration up to the prescribed height, starting at the minimum of the
finite set of heights. -/
theorem realSegmentTranslationHeightLowering
    (he : ∀ i, e (σ i) = -e i)
    (hProjection : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
    (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)
    (hUpper : ∀ i j, blockIndex B i < blockIndex B j → e j < e i)
    (hα : ∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i))
    (v₀ : TranslationTensorIndex n p m)
    (hsep : ∀ v : TranslationTensorIndex n p m,
      (∀ a, Monotone fun j => translationIndexWeight v (B.index a j)) → χ v = χ v₀ →
      realSegmentTranslationHeight e v = realSegmentTranslationHeight e v₀) :
    CoinductionCenterLowers.{0,0,0,0} Q π (χ v₀) ⊤ (H (realSegmentTranslationHeight e v₀)) := by
  classical
  let ht (v : TranslationTensorIndex n p m) : ℤ :=
    ∑ j, ((∑ i ∈ (v j).1.val, e i) - ∑ i ∈ (v j).2.val, e i)
  have heq (v) : realSegmentTranslationHeight e v = (ht v : ℝ) :=
    realSegmentTranslationHeight_intCast e v
  have lower (i : ℕ) : CoinductionCenterLowers.{0,0,0,0} Q π (χ v₀)
      (H ((ht v₀ : ℝ) - i)) (H (ht v₀ : ℝ)) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, sub_zero]
      exact CoinductionCenterLowers.refl _ _ _ _
    | succ i ih =>
      refine CoinductionCenterLowers.trans ?_ ih
      let a := ht v₀ - (i + 1 : ℕ)
      have ha : (a : ℝ) = (ht v₀ : ℝ) - (i + 1 : ℕ) := by simp [a]
      have ha' : (a : ℝ) + 1 = (ht v₀ : ℝ) - i := by rw [ha, Nat.cast_add, Nat.cast_one]; ring
      rw [← ha, ← ha']
      apply realSegmentTranslationLayerLowering e σ hσ Q hQ B a α c (χ v₀) he hProjection hGrade
        hUpper hα
      intro v hv he'
      have h := (hsep v.val hv he'.symm).symm.trans v.property
      rw [heq, ha, Nat.cast_add, Nat.cast_one] at h
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ ht ⟨v₀, Finset.mem_univ _⟩
  let i := (ht v₀ - ht v).toNat
  have hi : (ht v₀ : ℝ) - i = (ht v : ℝ) := by
    have hi' : (i : ℤ) = ht v₀ - ht v := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin v₀ (Finset.mem_univ _)))
    exact_mod_cast sub_eq_iff_eq_add.mpr (by omega : ht v₀ = ht v + (i : ℤ))
  have htop : H (ht v : ℝ) = ⊤ := by
    apply top_unique
    intro x _ y hy
    rw [heq, Int.cast_lt] at hy
    exact False.elim ((hmin y (Finset.mem_univ _)).not_gt hy)
  rw [heq v₀]
  simpa only [hi, htop] using lower i

local notation "I" => RealSegmentStringIndex r s
local notation "P" => @Sum.inl (Fin r) (Fin s ⊕ Fin s ⊕ Fin r)
local notation "U" => (fun j : Fin s => (Sum.inr (Sum.inl j) : I))
local notation "V" => (fun j : Fin s => (Sum.inr (Sum.inr (Sum.inl j)) : I))

variable (S T : TranslationSubset n p) (pad : Fin k → ℝ) (b b' t u a' : ℝ)
local notation "v₀" => (fun _ : Fin m => (S, T))

/-- The four-string inequalities isolate the extremal line of the twisted
tensor by a central operator on the source of each parabolic Lie map. -/
def RealSegmentExtremalLoweringStatement : Prop :=
  (∀ i, e (σ i) = -e i) →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j) →
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  (∀ i ∈ S.val, ∀ j ∉ S.val, e j < e i) → (∀ i ∈ T.val, ∀ j ∉ T.val, e i < e j) →
  0 < r → 0 < s → 0 ≤ u → u ≤ t → |b - b'| ≤ t - u → (a' = 0 ∨ a' = m) →
  (m : ℝ) * p ≤ r * (m : ℝ) + s * a' →
  realSegmentStringBase B c E pad = realSegmentFourStrings r s (b+t+m) (b'+u+a') (b'-u-a') (b-t-m) →
  realSegmentStringWeight E v₀ = realSegmentFourCorrections r s m a' →
  StringReversesBlock B E P → StringReversesBlock B E U → StringReversesBlock B E V →
  CoinductionCenterLowers.{0,0,0,0} Q π (χ v₀) ⊤ (realSegmentExtremalSubspace (m := m) S T)

theorem realSegmentExtremalLowering :
    RealSegmentExtremalLoweringStatement (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a' := by
  intro he hProjection hGrade hUpper hα hS hT hr hs hu hut hb ha' hbudget hbase h₀ hP hU hV
  rw [← realSegmentTranslationHighestLayer e S T hS hT]
  apply realSegmentTranslationHeightLowering B e σ hσ Q hQ α c he hProjection hGrade hUpper hα v₀
  intro v hv hχ
  exact (realSegmentTranslationLayerExclusion B c σ hσ E pad v v₀ b b' t u a' hr hs hu hut hb ha'
    hbudget hbase h₀ (weight_antitone B E hP v hv) (weight_antitone B E hU v hv)
    (weight_antitone B E hV v hv) hχ).2 e

#check RealSegmentExtremalLoweringStatement

end Langlands.NormalizedIntertwining.Archimedean
