import Langlands.Endoscopy.CoTempered.MixedOpposite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Proof of the opposite-type branch of Lemma 7.6.2 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Langlands.Endoscopy.LocalFactor Filter JacquetGamma
open scoped _root_.Topology

universe u g r i o w

namespace MixedOppositeProof

variable {q : ℝ}

theorem root_gt (hq : 1 < q) : 1 < Real.sqrt q := by
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hq

theorem root_ne (hq : 1 < q) : (Real.sqrt q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (root_gt hq)).ne'

/-- The denominator of `rawZetaTerm` at zero vanishes only for `z = 1` and `a = -(d-1)`. -/
theorem den_ne (hq : 1 < q) {z : ℂ} (hz : ‖z‖ = 1) {a : ℤ} {d : ℕ}
    (hne : z ≠ 1 ∨ a + ((d - 1 : ℕ) : ℤ) ≠ 0) :
    1 - z / ((Real.sqrt q : ℂ) ^ a * (Real.sqrt q : ℂ) ^ (d - 1)) ≠ 0 := by
  intro h
  have hr := root_ne hq
  have hAB : (Real.sqrt q : ℂ) ^ a * (Real.sqrt q : ℂ) ^ (d - 1) =
      (Real.sqrt q : ℂ) ^ (a + ((d - 1 : ℕ) : ℤ)) := by
    rw [zpow_add₀ hr, zpow_natCast]
  rw [hAB] at h
  have hne0 := zpow_ne_zero (a + ((d - 1 : ℕ) : ℤ)) hr
  have he : z = (Real.sqrt q : ℂ) ^ (a + ((d - 1 : ℕ) : ℤ)) := by
    rw [sub_eq_zero, eq_div_iff hne0, one_mul] at h
    exact h.symm
  have hh := congrArg norm he
  rw [hz, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  have h0 : a + ((d - 1 : ℕ) : ℤ) = 0 := by
    apply (zpow_right_strictMono₀ (root_gt hq)).injective
    simpa using hh.symm
  rw [h0, zpow_zero] at he
  exact hne.elim (· he) (· h0)

theorem term_zero (z : ℂ) (a : ℤ) (d : ℕ) :
    rawZetaTerm q z a d 0 =
      (-(Real.sqrt q : ℂ) ^ a / ((Real.sqrt q : ℂ) * z)) ^ (d - 1) *
        (1 - z * ((Real.sqrt q : ℂ) ^ (d - 1) / (Real.sqrt q : ℂ) ^ a)) /
        (1 - z / ((Real.sqrt q : ℂ) ^ a * (Real.sqrt q : ℂ) ^ (d - 1))) := by
  simp [rawZetaTerm]

theorem term_analytic (hq : 1 < q) {z : ℂ} (hz : ‖z‖ = 1) {a : ℤ} {d : ℕ}
    (hne : z ≠ 1 ∨ a + ((d - 1 : ℕ) : ℤ) ≠ 0) :
    AnalyticAt ℂ (rawZetaTerm q z a d) 0 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have hr := root_ne hq
  have ht : AnalyticAt ℂ (fun s : ℂ => Complex.exp (-s * Real.log q)) 0 :=
    (analyticAt_id.neg.mul analyticAt_const).cexp'
  have hA := zpow_ne_zero a hr
  have hB := pow_ne_zero (d - 1) hr
  show AnalyticAt ℂ (fun s => rawZetaTerm q z a d s) 0
  simp only [rawZetaTerm]
  refine (((analyticAt_const.div (analyticAt_const.mul ht)
    (mul_ne_zero (mul_ne_zero hr hz0) (Complex.exp_ne_zero _))).pow _).mul
    (analyticAt_const.sub ((analyticAt_const.mul ht).mul analyticAt_const))).div
    (analyticAt_const.sub ((analyticAt_const.mul ht).div analyticAt_const
      (mul_ne_zero hA hB))) ?_
  simpa using den_ne hq hz hne

/-- The terms at `(z, a)` and `(z⁻¹, -a)` cancel at zero. -/
theorem pair_one (hq : 1 < q) {z : ℂ} (hz : ‖z‖ = 1) {a : ℤ} {d : ℕ}
    (h1 : z ≠ 1 ∨ a + ((d - 1 : ℕ) : ℤ) ≠ 0) (h2 : z⁻¹ ≠ 1 ∨ -a + ((d - 1 : ℕ) : ℤ) ≠ 0) :
    rawZetaTerm q z a d 0 * rawZetaTerm q z⁻¹ (-a) d 0 = 1 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have hw : ‖z⁻¹‖ = 1 := by simp [hz]
  have hr := root_ne hq
  have D1 := den_ne hq hz h1
  have D2 := den_ne hq hw h2
  have hA := zpow_ne_zero a hr
  rw [term_zero, term_zero]
  rw [zpow_neg] at D2 ⊢
  generalize (Real.sqrt q : ℂ) ^ a = A at D1 D2 hA ⊢
  generalize hB : (Real.sqrt q : ℂ) ^ (d - 1) = B at D1 D2 ⊢
  generalize (Real.sqrt q : ℂ) = R at hB hr ⊢
  subst hB
  have e1 : 1 - z * (R ^ (d - 1) / A) =
      -(z * R ^ (d - 1) / A) * (1 - z⁻¹ / (A⁻¹ * R ^ (d - 1))) := by
    field_simp
    ring
  have e2 : 1 - z⁻¹ * (R ^ (d - 1) / A⁻¹) =
      -(z⁻¹ * A * R ^ (d - 1)) * (1 - z / (A * R ^ (d - 1))) := by
    field_simp
    ring
  rw [e1, e2]
  generalize (1 - z / (A * R ^ (d - 1))) = X at D1 ⊢
  generalize (1 - z⁻¹ / (A⁻¹ * R ^ (d - 1))) = Y at D2 ⊢
  generalize d - 1 = k
  have hp : (-A / (R * z)) * (-A⁻¹ / (R * z⁻¹)) = (R ^ 2)⁻¹ := by
    field_simp
  have hm : (z * R ^ k / A) * (z⁻¹ * A * R ^ k) = (R ^ 2) ^ k := by
    field_simp
    ring
  generalize (-A / (R * z)) = u at hp ⊢
  generalize (-A⁻¹ / (R * z⁻¹)) = v at hp ⊢
  calc _ = (u * v) ^ k * ((z * R ^ k / A) * (z⁻¹ * A * R ^ k)) * (Y / X * (X / Y)) := by ring
    _ = 1 := by
      rw [hp, hm, div_mul_div_cancel₀ D1, div_self D2, mul_one, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hr))]

/-- Products over a multiset of functions analytic at zero. -/
theorem multiset_analytic {Z : Multiset ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ z ∈ Z, AnalyticAt ℂ (f z) 0) :
    AnalyticAt ℂ (fun s => (Z.map fun z => f z s).prod) 0 := by
  induction Z using Multiset.induction_on with
  | empty => simpa using analyticAt_const
  | cons z Z ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h z (Multiset.mem_cons_self _ _)).mul
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))

theorem range_analytic {n : ℕ} {f : ℕ → ℂ → ℂ} (h : ∀ i < n, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun s => ∏ i ∈ Finset.range n, f i s) 0 := by
  induction n with
  | zero => simpa using analyticAt_const
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact (ih fun i hi => h i (by omega)).mul (h n (by omega))

/-- At the doubled weight zero, the product over a multiset closed under inversion of
the length-two terms is one. -/
theorem zero_weight (hq : 1 < q) {Z : Multiset ℂ} (hu : ∀ z ∈ Z, ‖z‖ = 1)
    (hi : Z.map (·⁻¹) = Z) : (Z.map fun z => rawZetaTerm q z 0 2 0).prod = 1 := by
  have hr := root_ne hq
  have hR : ∀ z ∈ Z, (Real.sqrt q : ℂ) - z ≠ 0 := by
    intro z hz h
    have hh := congrArg norm (sub_eq_zero.mp h)
    rw [hu z hz, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
    exact (root_gt hq).ne' hh
  have hf : ∀ z ∈ Z, rawZetaTerm q z 0 2 0 =
      ((Real.sqrt q : ℂ) - z⁻¹) / ((Real.sqrt q : ℂ) - z) := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((hu z hz) ▸ one_ne_zero)
    have hRz := hR z hz
    rw [term_zero]
    simp only [show (2 : ℕ) - 1 = 1 from rfl, zpow_zero, pow_one, div_one, one_mul]
    generalize (Real.sqrt q : ℂ) = R at hr hRz ⊢
    have h' : 1 - z / R = (R - z) / R := by field_simp
    have h'' : R - z⁻¹ = (R * z - 1) / z := by field_simp
    rw [h', h'', div_div_eq_mul_div, div_div, div_eq_div_iff hRz (mul_ne_zero hz0 hRz)]
    field_simp
    ring
  rw [Multiset.map_congr rfl hf, Multiset.prod_map_div]
  have hnum : (Z.map fun z => (Real.sqrt q : ℂ) - z⁻¹).prod =
      (Z.map fun z => (Real.sqrt q : ℂ) - z).prod := by
    conv_rhs => rw [← hi, Multiset.map_map]
    rfl
  rw [hnum, div_self]
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨z, hz, hz'⟩ := Multiset.mem_map.mp h
  exact hR z hz hz'

/-- The doubled weight of the single at GL index `i` and segment index `j`. -/
def weight (n k i j : ℕ) : ℤ :=
  2 * (i : ℤ) + 1 - (n : ℤ) + (0 + 2 * (j : ℤ) + 1 - (k : ℤ))

/-- Away from `z = 1` with matching parity, the raw products of the `k` segments of
length two cancel at zero. -/
theorem raw_segments (hq : 1 < q) {Z : Multiset ℂ} (hu : ∀ z ∈ Z, ‖z‖ = 1)
    (hi : Z.map (·⁻¹) = Z) {n k : ℕ} (hpar : (1 : ℂ) ∈ Z → n % 2 = k % 2) :
    ExtendsAtZero (fun s => ∏ j ∈ Finset.range k,
      raw q Z n (0 + 2 * (j : ℤ) + 1 - (k : ℤ)) 2 s) 1 := by
  have good : ∀ z ∈ Z, ∀ i < n, ∀ j < k, ∀ b : ℤ, (b = 1 ∨ b = -1) →
      z ≠ 1 ∨ b * weight n k i j + ((2 - 1 : ℕ) : ℤ) ≠ 0 := by
    intro z hz i hi j hj b hb
    by_cases h1 : z = 1
    · subst h1
      have := hpar hz
      right
      unfold weight
      rcases hb with rfl | rfl <;> omega
    · exact .inl h1
  refine ⟨_, ?_, ?_, EventuallyEq.rfl⟩
  · refine range_analytic fun j hj => ?_
    show AnalyticAt ℂ (fun s => ∏ i ∈ Finset.range n, (Z.map fun z =>
      rawZetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ) + (0 + 2 * (j : ℤ) + 1 - (k : ℤ))) 2 s).prod) 0
    refine range_analytic fun i hi => multiset_analytic fun z hz => ?_
    have := good z hz i hi j hj 1 (.inl rfl)
    simp only [weight, one_mul] at this
    exact term_analytic hq (hu z hz) this
  · show ∏ j ∈ Finset.range k, raw q Z n (0 + 2 * (j : ℤ) + 1 - (k : ℤ)) 2 0 = 1
    have e : ∏ j ∈ Finset.range k, raw q Z n (0 + 2 * (j : ℤ) + 1 - (k : ℤ)) 2 0 =
        ∏ x ∈ Finset.range k ×ˢ Finset.range n,
          (Z.map fun z => rawZetaTerm q z (weight n k x.2 x.1) 2 0).prod := by
      rw [Finset.prod_product]
      rfl
    rw [e]
    refine Finset.prod_involution (fun x _ => (k - 1 - x.1, n - 1 - x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ hx
      obtain ⟨hj, hi'⟩ := Finset.mem_product.mp hx
      simp only [Finset.mem_range] at hj hi'
      have hneg : weight n k (n - 1 - i) (k - 1 - j) = -weight n k i j := by
        unfold weight
        have h1 : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - i := by omega
        have h2 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - j := by omega
        rw [h1, h2]
        ring
      simp only [hneg]
      conv_lhs => arg 2; rw [← hi, Multiset.map_map]
      rw [← Multiset.prod_map_mul]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Function.comp_apply]
      refine pair_one hq (hu z hz) ?_ ?_
      · simpa using good z hz i hi' j hj 1 (.inl rfl)
      · by_cases h : z = 1
        · subst h
          right
          simpa using good 1 hz i hi' j hj (-1) (.inr rfl)
        · exact .inl (inv_ne_one.mpr h)
    · rintro ⟨j, i⟩ hx hne heq
      obtain ⟨hj, hi'⟩ := Finset.mem_product.mp hx
      simp only [Finset.mem_range] at hj hi'
      simp only [Prod.mk.injEq] at heq
      have h0 : weight n k i j = 0 := by
        unfold weight
        omega
      exact hne (by simpa [h0] using zero_weight hq hu hi)
    · rintro ⟨j, i⟩ hx
      obtain ⟨hj, hi'⟩ := Finset.mem_product.mp hx
      simp only [Finset.mem_range] at hj hi'
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    · rintro ⟨j, i⟩ hx
      obtain ⟨hj, hi'⟩ := Finset.mem_product.mp hx
      simp only [Finset.mem_range] at hj hi'
      simp only [Prod.mk.injEq]
      omega

/-- Two strings of singles against the two strings of the segments `∓1`. -/
theorem string_swap (P : ℤ → ℕ → ℂ → ℂ) {d : ℕ} (hd : 2 ≤ d) (s : ℂ) :
    string P 0 (d - 2) s * string P 0 d s = string P (-1) (d - 1) s * string P 1 (d - 1) s := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have h1 : string P 0 (e + 2) s = string P (-1) (e + 1) s * P ((e : ℤ) + 1) 1 s := by
    unfold string
    rw [Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have h2 : string P 1 (e + 1) s = string P 0 e s * P ((e : ℤ) + 1) 1 s := by
    unfold string
    rw [Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  simp only [show e + 2 - 2 = e by omega, show e + 2 - 1 = e + 1 by omega]
  rw [h1, h2]
  ring

/-- The singles of the `k` segments of length two are the strings centered at `∓1`. -/
theorem segment_singles (P : ℤ → ℕ → ℂ → ℂ) (k : ℕ) (s : ℂ) :
    ∏ j ∈ Finset.range k, string P (0 + 2 * (j : ℤ) + 1 - (k : ℤ)) 2 s =
      string P (-1) k s * string P 1 k s := by
  unfold string
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  congr 1 <;> congr 1 <;> push_cast <;> ring

theorem mul_ext {f g : ℂ → ℂ} {v w : ℂ} (hf : ExtendsAtZero f v)
    (hg : ExtendsAtZero g w) : ExtendsAtZero (fun s => f s * g s) (v * w) := by
  obtain ⟨F, hF, eF, pF⟩ := hf
  obtain ⟨G, hG, eG, pG⟩ := hg
  exact ⟨_, hF.mul hG, by rw [Pi.mul_apply, eF, eG], pF.mul pG⟩

end MixedOppositeProof

open MixedOppositeProof

theorem mixedOpposite : MixedOppositeStatement.{u,g,r,i,o,w} := by
  intro hMG hIZ hRZ hJZ W _ X C D' hC H hsu hsu' hpar hb hres
  have hamb : X.D.ambientValue = 1 := by
    simp [StarData.ambientValue, StarMember.value, hsu]
  have hamb' : D'.ambientValue = 1 := by
    simp [StarData.ambientValue, StarMember.value, hsu']
  have hd := C.hd
  have hl : 0 < C.d - 1 := by omega
  have hcross : ExtendsAtZero (MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ
      H.A (swapRep X.D.factors.gl)) 1 := by
    have hpar' : (1 : ℂ) ∈ H.Z → X.D.b % 2 = (C.d - 1) % 2 := by
      intro h1
      have hc := Multiset.count_pos.mpr h1
      rw [H.trivial] at hc
      have hρ : X.block = C.ρ := by
        by_contra hne
        simp [hne] at hc
      have := hpar hρ
      omega
    obtain ⟨G, hG, hG0, hfG⟩ := raw_segments H.hq H.unitary H.inverse (k := C.d - 1) hpar'
    refine ⟨G, hG, hG0, H.cross.trans (EventuallyEq.trans ?_ hfG)⟩
    have hseg : ∀ j ∈ Finset.range (C.d - 1), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        string H.P (0 + 2 * (j : ℤ) + 1 - ((C.d - 1 : ℕ) : ℤ)) 2 s /
          H.P (0 + 2 * (j : ℤ) + 1 - ((C.d - 1 : ℕ) : ℤ)) 2 s =
          raw H.q H.Z X.D.b (0 + 2 * (j : ℤ) + 1 - ((C.d - 1 : ℕ) : ℤ)) 2 s ∧
        H.P (0 + 2 * (j : ℤ) + 1 - ((C.d - 1 : ℕ) : ℤ)) 2 s ≠ 0 := fun j _ =>
      (H.segment _ 2 two_pos).and (H.regular _ 2 two_pos)
    filter_upwards [(Filter.eventually_all_finset _).mpr hseg] with s hs
    have hprod : ∏ j ∈ Finset.range (C.d - 1),
        raw H.q H.Z X.D.b (0 + 2 * (j : ℤ) + 1 - ((C.d - 1 : ℕ) : ℤ)) 2 s =
        (∏ j ∈ Finset.range (C.d - 1),
          string H.P (0 + 2 * (j : ℤ) + 1 - ((C.d - 1 : ℕ) : ℤ)) 2 s) /
        MixedGamma.segments H.P 0 (C.d - 1) 2 s := by
      rw [MixedGamma.segments, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j hj => (hs j hj).1.symm
    rw [hprod, segment_singles, ← string_swap _ hd]
  refine ⟨hamb, hamb', hcross, fun hD' => ?_⟩
  have hG := hMG hIZ hRZ hJZ X C D' hC H
  obtain ⟨hJ1, hJ2⟩ := hJZ hIZ H.q H.Z X.block C.ρ X.D.b C.d C.t H.hq H.unitary H.inverse
    H.trivial X.D.factors.b.pos C.hd C.dt C.parity.symm
  have hsign : jacquetSign X.block C.ρ X.D.b C.d C.t = 1 := by
    unfold jacquetSign
    split_ifs with h
    · exact absurd h.2.2.2 (hpar h.1)
    · rfl
  have hjp : ExtendsAtZero (jacquetProduct H.q H.Z X.D.b C.d C.t) 1 := by
    obtain ⟨F, hF, hF0, hfF⟩ := hJ2
    exact ⟨F, hF, hF0.trans hsign, hJ1.trans hfF⟩
  unfold StarData.Equation at hD' ⊢
  rw [hamb', hb, hres] at hD'
  rw [hamb]
  obtain ⟨F, hF, hF0, hfF⟩ := mul_ext (mul_ext hjp hD') hcross
  exact ⟨F, hF, by rw [hF0]; ring, hG.trans hfF⟩

end Langlands.Endoscopy.CoTempered
