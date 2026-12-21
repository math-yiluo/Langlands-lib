import Langlands.Global.GeneralLinearResidualDatumMatchedGrowth

/-! # Strict decay inequalities from matched height profiles -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry Set Filter
open scoped InnerProductSpace ComplexConjugate Classical Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {s : Fin b → ℂ} {α : Type*} {L : Fin b → α}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

local notation "K" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)

/-- A common rate for decay in the first argument and growth in the second,
allowing any fixed shift of the second argument. -/
def gramRayDecay (y : Y) (A : ℝ) : Submodule ℂ K where
  carrier := {G | ∀ z : Y, ∃ M : ℝ, ∀ t r : ℝ, 0 ≤ r →
    ‖G (t • y) (z + r • y)‖ ≤ M * Real.exp (-(t * A)) * Real.exp (r * A)}
  zero_mem' := fun z => ⟨0, fun _ _ _ => by simp⟩
  add_mem' := by
    intro G H hG hH z
    obtain ⟨M, hM⟩ := hG z
    obtain ⟨N, hN⟩ := hH z
    refine ⟨M + N, fun t r hr => ?_⟩
    rw [add_mul, add_mul, Pi.add_apply, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hM t r hr) (hN t r hr))
  smul_mem' := by
    intro c G hG z
    obtain ⟨M, hM⟩ := hG z
    refine ⟨‖c‖ * M, fun t r hr => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc ‖c‖ M, mul_assoc ‖c‖]
    exact mul_le_mul_of_nonneg_left (hM t r hr) (norm_nonneg _)

variable {y : Fin b → ℝ} {A : ℝ}

theorem gramRayDecay_translate {G : K} (h : G ∈ gramRayDecay y A) (u : Y) :
    (fun v z => G v (z + u)) ∈ gramRayDecay y A := by
  intro z
  obtain ⟨M, hM⟩ := h (z + u)
  exact ⟨M, fun t r hr => by dsimp only; rw [add_right_comm z]; exact hM t r hr⟩

theorem positive_of_gramRayDecay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {v : (Fin b → ℝ) → E} (w : E)
    (hp : ∀ z, ⟪w, v z⟫_ℂ = heightShiftCharacter z s)
    (hG : (fun z t => ⟪v z, v t⟫_ℂ) ∈ gramRayDecay y A) (ha : 0 < A) :
    0 < heightRaySlope (fun i => (s i).re) y := by
  obtain ⟨M, hM⟩ := hG 0
  have hd : HasDecayingGramRay (fun t : ℝ => v (t • y)) := by
    apply HasDecayingGramRay.of_bound (B := M) ha
    · intro t ht
      simpa only [zero_add, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        using hM t t ht
    · intro r
      obtain ⟨N, hN⟩ := hG (r • y)
      exact ⟨N, fun t => by simpa using hN t 0 le_rfl⟩
  have h := hd.positive w (a := ∑ j, s j * y j) (fun t => (hp _).trans (heightShiftCharacter_ray s y t))
  simpa only [heightRaySlope, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using h

theorem HeightIntervalChart.planeEntry_decay (B : HeightIntervalChart b) (x : B.Centre)
    (τ : Equiv.Perm (Fin b)) (G : IntervalCentreEuclideanSpace B.m B.d → ℂ)
    (h : heightRaySlope (B.realSlots x ∘ τ) y ≤ heightRaySlope (B.realSlots x) y) :
    B.planeEntry x τ G ∈ gramRayDecay y (heightRaySlope (B.realSlots x) y) := by
  intro z
  let c := ‖heightShiftCharacter (-z) (B.planeParameter x 0 ∘ τ)‖
  refine ⟨(∫ v, ‖G v‖) * c, fun t r hr => ?_⟩
  rw [planeEntry, Complex.norm_conj]
  apply (norm_integral_le_integral_norm _).trans
  have he (v) : ‖G v * weylHeightTest τ (t • y) (z + r • y) (B.planeParameter x v)‖ =
      ‖G v‖ * c * Real.exp (-(t * heightRaySlope (B.realSlots x) y)) *
        Real.exp (r * heightRaySlope (B.realSlots x ∘ τ) y) := by
    rw [norm_mul, norm_weylHeightTest_eq τ _ _ (t := B.planeParameter x 0) (fun i => by
      rw [B.planeParameter_re_realSlots, B.planeParameter_re_realSlots])]
    simp only [weylHeightTest, neg_add, heightShiftCharacter_add, Pi.mul_apply, norm_mul]
    have hh (w : Z) (q : ℝ) : ‖heightShiftCharacter (q • y) w‖ =
        Real.exp (-(q * heightRaySlope (fun i => (w i).re) y)) := by
      rw [heightShiftCharacter_ray, Complex.norm_exp]
      simp [heightRaySlope, Complex.re_sum, mul_comm]
    rw [← neg_smul, hh, hh]
    simp only [Function.comp_apply, B.planeParameter_re_realSlots, neg_mul, neg_neg]
    unfold c
    rw [show (fun i => B.realSlots x (τ i)) = B.realSlots x ∘ τ from rfl]
    ring
  simp only [he, integral_mul_const]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr))
  unfold c
  positivity

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}

omit [CompactSpace (AdeleQuotient F)] in
theorem groupedEntry_decay (hc : C.HasCorootChart) {B : HeightIntervalChart b} {x : B.Centre}
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (B.planeParameter x v)))
    (h : ∀ i, heightRaySlope (B.realSlots x ∘ C.weylOrder hc i) y ≤ heightRaySlope (B.realSlots x) y) :
    B.groupedEntry x (C.blockSum hc f g) ∈ gramRayDecay y (heightRaySlope (B.realSlots x) y) := by
  let kernel := fun i => C.weightedPlaneKernel i B f x (fun v => g i (B.planeParameter x v))
  have hK (i : Fin C.l) (_ : i ∈ Finset.univ) : Integrable (kernel i) := by
    obtain ⟨hm, M, N, hM, hn⟩ := hg i
    exact C.integrable_weightedPlaneKernel hf hs i B hB x hm.aestronglyMeasurable hM N hn
  unfold HeightIntervalChart.groupedEntry
  rw [B.groupedPlanePairing_eq_sum Finset.univ x (C.weylOrder hc) kernel hK
    (G := fun y z v => C.blockSum hc f g y z (B.planeParameter x v))
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)]
  exact Submodule.sum_mem _ fun i _ => B.planeEntry_decay _ _ _ (h i)

end DatumGramContour
open DatumGramContour
local notation "GL" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "E" => Lp ℂ 2 (normOneRationalQuotientHaarMeasure F GL)

theorem HasDatumPacketEvaluation.matched_positive (H : HasDatumPacketEvaluation d hd S φ s)
    {x : Y} (hx : IsMatchedGapProfile (sourceLabels S) s x) (hy : ∑ i, y i = 0)
    (ha : 0 < heightRaySlope x y)
    (hm : ∀ τ : Equiv.Perm (Fin b), heightRaySlope (x ∘ τ) y ≤ heightRaySlope x y) :
    0 < heightRaySlope (fun i => (s i).re) y := by
  have hb : 0 < b := by
    by_contra! hn
    have : IsEmpty (Fin b) := ⟨fun i => hn.not_gt (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    simp [heightRaySlope] at ha
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨g, R, hg⟩ := (cuspidalPairGrowth F).inversion hb hS hφ C hc
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ (1 + 1) 1 one_pos
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let D := datumSingletonChart d hb
  let u := D.centreOfHeights (fun i => (1 + 1) * x i)
  have hsub (i j : Fin b) : D.realSlots u i - D.realSlots u j = (1 + 1) * (x i - x j) := by
    rw [singleton_realSlots, mul_sub]
    exact D.centreOfHeights_sub _ i j
  have hanti : Antitone (D.realSlots u) := fun i j hij => sub_nonneg.mp (by
    rw [hsub]; exact mul_nonneg (by positivity) (sub_nonneg.mpr (hx.1 hij)))
  have heq (τ : Equiv.Perm (Fin b)) : heightRaySlope (D.realSlots u ∘ τ) y =
      (1 + 1) * heightRaySlope (x ∘ τ) y := by
    let k : Fin b := ⟨0, hb⟩
    let a₀ := D.realSlots u k - (1 + 1) * x k
    have ht (i : Fin b) : D.realSlots u (τ i) = (1 + 1) * x (τ i) + a₀ := by
      unfold a₀
      linarith [hsub (τ i) k]
    simp only [heightRaySlope, Function.comp_apply, ht, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, hy, mul_zero, add_zero]
  have hid : heightRaySlope (D.realSlots u) y = (1 + 1) * heightRaySlope x y := heq (Equiv.refl _)
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  have hpair : (fun u v => ⟪V u, V v⟫_ℂ) = ((c : ℂ) * (m : ℂ)) •
      D.groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
    rw [mul_smul, ← hav, ← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun u => funext fun v => he _ hu hf hs u v
  have hD := HeightIntervalChart.datumSingletonChart_matches d hb
  suffices hv : ∃ (V' : Y → E) (w' : E), (∀ z, ⟪w', V' z⟫_ℂ = heightShiftCharacter z s) ∧
      (fun a b => ⟪V' a, V' b⟫_ℂ) ∈ gramRayDecay y (heightRaySlope (D.realSlots u) y) by
    obtain ⟨V', w', hp', hG'⟩ := hv
    exact positive_of_gramRayDecay w' hp' hG' (by rw [hid]; positivity)
  refine hG.exists_gram_of_segment hc hD hf hs one_pos hanti ?_ ?_ ?_ w hp hpair _ ?_ ?_
  · rw [singleton_realSlots]; exact (hX.2 _).antitone
  · intro a ha hgap
    obtain ⟨hlt, hL⟩ := mem_dominantPairs.mp ha
    rw [hsub]
    exact le_mul_of_one_le_right (by positivity) (hx.2 _ _ hlt hL hgap)
  · intro a ha
    have hlt := (mem_dominantPairs.mp ha).1
    rw [singleton_realSlots]
    exact ((hX.1.1 (b - 1)).1.1 _ _ hlt (by change a.1.val < b - 1; omega)).le
  · exact fun _ h t => gramRayDecay_translate h t
  · intro G hreg
    apply groupedEntry_decay hc hD hf hs hreg.left
    intro i
    rw [heq, hid]
    exact mul_le_mul_of_nonneg_left (hm _) (by positivity)

end Langlands.Global.GeneralLinearResidual
