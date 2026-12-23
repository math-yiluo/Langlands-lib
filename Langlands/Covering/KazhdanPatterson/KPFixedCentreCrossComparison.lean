import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedSelection

/-! # Comparing two distinguished test places by inclusion and exclusion -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson
open scoped Classical

variable {I V : Type} [Fintype V] {T : V → Type}
  (u : ∀ v, T v → ℂ) (t : ∀ v, I → T v → ℂ) (R : ∀ v, T v → Prop)
  (A : I → Prop) (d : I → ℂ) {b w : V} (g : T b) (f : T w)

/-- Product comparison with a common weight function whenever at least
one of two distinguished places retains its prescribed test. -/
def HasKPCrossComparison : Prop :=
  ∀ x : ∀ v, T v, (∀ v, R v (x v)) → (x b = g ∨ x w = f) →
    HasSum (fun i => if A i then (∏ v, t v i (x v)) * d i else 0) (∏ v, u v (x v))

variable {u t R A d g f}

/-- Divide the contributing terms by the product of source traces. -/
theorem HasKPCrossComparison.normalize (h : HasKPCrossComparison u t R A d g f)
    (x : ∀ v, T v) (hx : ∀ v, R v (x v) ∧ u v (x v) ≠ 0) (he : x b = g ∨ x w = f) :
    HasSum (fun i => if A i then (∏ v, t v i (x v) / u v (x v)) * d i else 0) 1 := by
  have hn : (∏ v, u v (x v)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => (hx v).2
  have hs := (h x (fun v => (hx v).1) he).div_const (∏ v, u v (x v))
  rw [div_self hn] at hs
  apply hs.congr_fun
  intro i
  by_cases hi : A i
  · simp only [ite_eq_left hi,Finset.prod_div_distrib,div_mul_eq_mul_div]
  · simp only [ite_eq_right hi,zero_div]

/-- For three normalized comparisons some index has a negative real
contribution to the first sum minus the other two. -/
theorem kpNegativeDifference {F B D : I → ℂ}
    (hf : HasSum (fun i => if A i then F i else 0) 1)
    (hb : HasSum (fun i => if A i then B i else 0) 1)
    (hd : HasSum (fun i => if A i then D i else 0) 1) :
    ∃ i, A i ∧ (F i - B i - D i).re < 0 := by
  have hs := Complex.hasSum_re ((hf.sub hb).sub hd)
  by_contra! hn
  have hle := hasSum_le (fun i => show (0 : ℝ) ≤ _ from by
    by_cases hi : A i
    · simpa only [ite_eq_left hi] using hn i hi
    · simp [hi]) hasSum_zero hs
  norm_num at hle

/-- Keep the original tests at both places, then replace each separately
by a selector. A discrepancy forces either an index detected at both
places with equal match status, or an unlisted mismatch at one place
detected by the original test at the other. -/
theorem HasKPCrossComparison.witness (h : HasKPCrossComparison u t R A d g f)
    (hne : b ≠ w) (hg : R b g ∧ u b g ≠ 0) (hf : R w f ∧ u w f ≠ 0)
    (M L : V → I → Prop) (he : ∀ v i, M v i → ∀ x, t v i x = u v x)
    (hs : ∀ v, ∃ x, (R v x ∧ u v x ≠ 0) ∧ ∀ i, L v i → ¬ M v i → t v i x = 0) :
    ∃ i, A i ∧ d i ≠ 0 ∧ (∀ v, v ≠ b → v ≠ w → L v i → M v i) ∧
      ((t b i g ≠ 0 ∧ t w i f ≠ 0 ∧ (M b i ↔ M w i)) ∨
        (t w i f ≠ 0 ∧ ¬ L b i ∧ ¬ M b i) ∨ (t b i g ≠ 0 ∧ ¬ L w i ∧ ¬ M w i)) := by
  choose z hz hz' using hs
  let B := Function.update z w f
  let D := Function.update z b g
  let F := Function.update B b g
  have hBb : B b = z b := Function.update_of_ne hne _ _
  have hBw : B w = f := Function.update_self _ _ _
  have hDw : D w = z w := Function.update_of_ne hne.symm _ _
  have hDb : D b = g := Function.update_self _ _ _
  have hFb : F b = g := Function.update_self _ _ _
  have hFw : F w = f := (Function.update_of_ne hne.symm _ _).trans hBw
  have hFB (v) (hv : v ≠ b) : F v = B v := Function.update_of_ne hv _ _
  have hFD (v) (hv : v ≠ w) : F v = D v := by
    by_cases hb : v = b
    · subst v; exact hFb.trans hDb.symm
    exact (hFB v hb).trans ((Function.update_of_ne hv _ _).trans (Function.update_of_ne hb _ _).symm)
  let p (v : V) (x : T v) := R v x ∧ u v x ≠ 0
  have hB (v) : p v (B v) := by
    by_cases hv : v = w
    · subst v; rw [hBw]; exact hf
    rw [show B v = z v from Function.update_of_ne hv _ _]; exact hz v
  have hD (v) : p v (D v) := by
    by_cases hv : v = b
    · subst v; rw [hDb]; exact hg
    rw [show D v = z v from Function.update_of_ne hv _ _]; exact hz v
  have hF (v) : p v (F v) := by
    by_cases hv : v = b
    · subst v; rw [hFb]; exact hg
    rw [hFB v hv]; exact hB v
  let q (x : ∀ v, T v) (i : I) := (∏ v, t v i (x v) / u v (x v)) * d i
  obtain ⟨i,hi,hn⟩ := kpNegativeDifference (A := A) (F := q F) (B := q B) (D := q D)
    (h.normalize F hF (.inl hFb)) (h.normalize B hB (.inr hBw)) (h.normalize D hD (.inl hDb))
  have zero (x : ∀ v, T v) (v : V) (hx : t v i (x v) = 0) : q x i = 0 := by
    have h0 : (∏ j, t j i (x j) / u j (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hx,zero_div])
    exact mul_eq_zero_of_left h0 _
  have nz (h0 : q F i = 0) (h1 : q B i = 0) (h2 : q D i = 0) : False := by
    simp [h0,h1,h2] at hn
  refine ⟨i,hi,fun hd => ?_,?_,?_⟩
  · simp [q,hd] at hn
  · intro v hv hv' hl
    by_contra hm
    have hBv : B v = z v := Function.update_of_ne hv' _ _
    have hDv : D v = z v := Function.update_of_ne hv _ _
    exact nz (zero F v (by rw [hFB v hv,hBv]; exact hz' v i hl hm))
      (zero B v (by rw [hBv]; exact hz' v i hl hm)) (zero D v (by rw [hDv]; exact hz' v i hl hm))
  by_cases hu : t w i f ≠ 0 ∧ ¬ L b i ∧ ¬ M b i
  · exact .inr (.inl hu)
  by_cases hv : t b i g ≠ 0 ∧ ¬ L w i ∧ ¬ M w i
  · exact .inr (.inr hv)
  have eb : q B i = if M b i then q F i else 0 := by
    split_ifs with hm
    · apply congrArg (· * d i)
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases heq : v = b
      · subst v
        rw [he b i hm,he b i hm,div_self (hB b).2,div_self (hF b).2]
      rw [hFB v heq]
    by_cases hl : L b i
    · exact zero B b (by rw [hBb]; exact hz' b i hl hm)
    exact zero B w (by rw [hBw]; exact Classical.byContradiction (fun h' => hu ⟨h',hl,hm⟩))
  have ew : q D i = if M w i then q F i else 0 := by
    split_ifs with hm
    · apply congrArg (· * d i)
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases heq : v = w
      · subst v
        rw [he w i hm,he w i hm,div_self (hD w).2,div_self (hF w).2]
      rw [hFD v heq]
    by_cases hl : L w i
    · exact zero D w (by rw [hDw]; exact hz' w i hl hm)
    exact zero D b (by rw [hDb]; exact Classical.byContradiction (fun h' => hv ⟨h',hl,hm⟩))
  have hnF : q F i ≠ 0 := by
    intro h0
    exact nz h0 (by simp [eb,h0]) (by simp [ew,h0])
  left
  refine ⟨fun h0 => hnF (zero F b (by rw [hFb,h0])),fun h0 => hnF (zero F w (by rw [hFw,h0])),?_⟩
  constructor
  · intro hb
    by_contra hw
    simp [eb,ew,hb,hw] at hn
  · intro hw
    by_contra hb
    simp [eb,ew,hb,hw] at hn

end Langlands.KazhdanPatterson
