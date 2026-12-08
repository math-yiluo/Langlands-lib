import Langlands.Representation.Aubert.LengthMinimality
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermAbstract
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermAnalysis

/-!
# Abstract ingredients of the pairing of intertwining integrals on a root divisor

This module collects the parts of the proof of the divisor pairing of Kazhdan and Patterson
that do not involve the cover.

* `prod_inversions_erase_eq`: for a positive root `α = (i, j)` of `GL_r`, `s = (i j)` and a
  permutation `w` with `α ∈ N(w)`, a function `R` on positive roots that is invariant under `s`
  (where `s` keeps a root positive) and satisfies `R(i, k) R(k, j) = 1` for `i < k < j` has
  `∏_{N(w) ∖ {α}} R = ∏_{N(w s)} R`. Here `N(u)` is the set of positive roots `(p, q)`, `p < q`,
  with `u q < u p`.
* `eta_swap`: a function on pairs that is multiplicative along chains `a < b < d` and trivial at
  `α` is invariant under `s` on the positive roots other than `α` that `s` keeps positive.
* `divisor_pairing_core`: for a nonzero natural number `n` (the scale in
  `z_β(ν) = n(ν_p - ν_q)`), from normalized identities `P_w M₁ = Q_w h₁` and
  `P_{ws} M₂ = Q_{ws} h₂`, the relation `H₁ h₁ = H₂ h₂` on the divisor `z_α = z₀`, a simple pole
  of the factor of `α` with opposite residues, and the relations between the other factors, the
  values `c₁`, `c₂` of `M₁`, `M₂` at a point `ν₁` of the divisor satisfy
  `H₁(ν₁) c₁(ν₁) + H₂(ν₁) c₂(ν₁) = 0`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.DivisorPairing

open Filter Set
open scoped _root_.Topology

section Combinatorics

variable {r : ℕ}

/-- A product over all pairs of a function that is `1` off the rows and columns of `i` and `j`
and at the four pairs of `{i, j}` is the product over `k` of its values at `(i, k)`, `(j, k)`,
`(k, i)` and `(k, j)`. -/
theorem prod_eq_prod_cross {G : Type*} [CommMonoid G] {i j : Fin r} (hij : i ≠ j)
    (F : Fin r × Fin r → G)
    (h0 : ∀ p q : Fin r, p ≠ i → p ≠ j → q ≠ i → q ≠ j → F (p, q) = 1)
    (hii : F (i, i) = 1) (hjj : F (j, j) = 1) (hij1 : F (i, j) = 1) (hji1 : F (j, i) = 1) :
    ∏ x, F x = ∏ k, (F (i, k) * F (j, k) * (F (k, i) * F (k, j))) := by
  classical
  have hrow : ∀ p, p ≠ i → p ≠ j → ∏ q, F (p, q) = F (p, i) * F (p, j) := by
    intro p hpi hpj
    exact Finset.prod_eq_mul i j hij (fun q _ hq => h0 p q hpi hpj hq.1 hq.2)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  have key : ∀ p, ∏ q, F (p, q) =
      ((if p = i then ∏ q, F (i, q) else 1) * (if p = j then ∏ q, F (j, q) else 1)) *
        (F (p, i) * F (p, j)) := by
    intro p
    by_cases hpi : p = i
    · subst hpi
      simp [hij, hii, hij1]
    · by_cases hpj : p = j
      · subst hpj
        simp [hpi, hji1, hjj]
      · simp [hpi, hpj, hrow p hpi hpj]
  rw [Fintype.prod_prod_type, Finset.prod_congr rfl (fun p _ => key p), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.prod_mul_distrib]

/-- **The product of normalizing factors over `N(w) ∖ {α}` and over `N(w s)`.** Let
`α = (i, j)`, `i < j`, `s = (i j)` and `w` a permutation with `w j < w i`, i.e. `α ∈ N(w)`. Let
`R` be a function on pairs, with values in a commutative group, such that `R(s p, s q) = R(p, q)`
for every positive root `(p, q) ≠ α` with `s p < s q`, and `R(i, k) R(k, j) = 1` for
`i < k < j`. Then the product of `R` over `N(w) ∖ {α}` equals its product over `N(w s)`. -/
theorem prod_inversions_erase_eq {H : Type*} [CommGroup H] {i j : Fin r} (hij : i < j)
    (w : Equiv.Perm (Fin r)) (hw : w j < w i) (R : Fin r × Fin r → H)
    (h1 : ∀ p q : Fin r, p < q → (p, q) ≠ (i, j) → Equiv.swap i j p < Equiv.swap i j q →
      R (Equiv.swap i j p, Equiv.swap i j q) = R (p, q))
    (h2 : ∀ k : Fin r, i < k → k < j → R (i, k) * R (k, j) = 1) :
    ∏ p ∈ (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1)).erase (i, j),
        R p =
      ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧
        (w * Equiv.swap i j) p.2 < (w * Equiv.swap i j) p.1), R p := by
  classical
  set s := Equiv.swap i j with hs
  have hsi : s i = j := Equiv.swap_apply_left i j
  have hsj : s j = i := Equiv.swap_apply_right i j
  have hsk : ∀ k, k ≠ i → k ≠ j → s k = k := fun k hki hkj =>
    Equiv.swap_apply_of_ne_of_ne hki hkj
  have hne : i ≠ j := hij.ne
  let A₁ : Fin r × Fin r → H := fun x =>
    if x.1 < x.2 ∧ w x.2 < w x.1 ∧ x ≠ (i, j) then R x else 1
  let A₂ : Fin r × Fin r → H := fun x => if x.1 < x.2 ∧ w (s x.2) < w (s x.1) then R x else 1
  let τ : Fin r × Fin r ≃ Fin r × Fin r := Equiv.prodCongr s s
  have hL : ∏ p ∈ (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧
      w p.2 < w p.1)).erase (i, j), R p = ∏ x, A₁ x := by
    have he : (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1)).erase
        (i, j) = Finset.univ.filter (fun p : Fin r × Fin r =>
          p.1 < p.2 ∧ w p.2 < w p.1 ∧ p ≠ (i, j)) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [he, Finset.prod_filter]
  have hR : ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧
      (w * s) p.2 < (w * s) p.1), R p = ∏ x, A₂ (τ x) := by
    rw [Finset.prod_filter]
    exact (Fintype.prod_equiv τ (fun x => A₂ (τ x)) A₂ (fun x => rfl)).symm
  rw [hL, hR]
  let F : Fin r × Fin r → H := fun x => A₁ x * (A₂ (τ x))⁻¹
  suffices hF : ∏ x, F x = 1 by
    have h := hF
    simp only [F, Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h
    exact mul_inv_eq_one.mp h
  have hτ : ∀ p q, τ (p, q) = (s p, s q) := fun p q => rfl
  have hwk : ∀ k, k ≠ i → w k ≠ w i := fun k hk h => hk (w.injective h)
  have hwk' : ∀ k, k ≠ j → w k ≠ w j := fun k hk h => hk (w.injective h)
  have hss : ∀ k, s (s k) = k := fun k => Equiv.swap_apply_self i j k
  rw [prod_eq_prod_cross hne F]
  · refine Finset.prod_eq_one fun k _ => ?_
    rcases eq_or_ne k i with rfl | hki
    · simp [F, A₁, A₂, hτ, hsi, hsj, hw.not_gt, hij.not_gt]
    rcases eq_or_ne k j with rfl | hkj
    · simp [F, A₁, A₂, hτ, hsi, hsj, hw.not_gt, hij.not_gt]
    have hsk' := hsk k hki hkj
    rcases lt_or_gt_of_ne hki with hk | hk
    · -- k < i
      have hkj' : k < j := hk.trans hij
      have hRk : R (k, j) = R (k, i) := by
        have := h1 k i hk (fun h => hki (congrArg Prod.fst h)) (by rw [hsk', hsi]; exact hkj')
        rwa [hsk', hsi] at this
      simp [F, A₁, A₂, hτ, hsi, hsj, hsk', hk, hkj', hk.not_gt, hkj'.not_gt, hki, hRk]
      split_ifs <;> simp
    · rcases lt_or_gt_of_ne hkj with hk' | hk'
      · -- i < k < j
        simp only [F, A₁, A₂, hτ, hsi, hsj, hsk', hk, hk', hk.not_gt, hk'.not_gt, hki, hkj,
          true_and, false_and, ite_false, inv_one, mul_one, one_mul, Ne, Prod.mk.injEq,
          not_false_eq_true, and_true, and_false]
        rcases lt_or_gt_of_ne (hwk' k hkj) with hw1 | hw1
        · have hw2 : w k < w i := hw1.trans hw
          simp [hw1, hw2, hw1.not_gt, hw2.not_gt]
        · rcases lt_or_gt_of_ne (hwk k hki) with hw2 | hw2
          · simp [hw1, hw2, hw1.not_gt, hw2.not_gt, h2 k hk hk']
          · have hw3 : w j < w k := hw.trans hw2
            simp [hw2, hw3, hw2.not_gt, hw3.not_gt]
      · -- j < k
        have hik : i < k := hij.trans hk'
        have hRk : R (j, k) = R (i, k) := by
          have := h1 i k hik (fun h => hkj (congrArg Prod.snd h)) (by rw [hsk', hsi]; exact hk')
          rwa [hsk', hsi] at this
        simp [F, A₁, A₂, hτ, hsi, hsj, hsk', hik, hk', hik.not_gt, hk'.not_gt, hki, hkj, hRk]
        split_ifs <;> simp
  · intro p q hpi hpj hqi hqj
    simp [F, A₁, A₂, hτ, hsk p hpi hpj, hsk q hqi hqj, hpi]
    split_ifs <;> simp
  · simp [F, A₁, A₂, hτ, hsi]
  · simp [F, A₁, A₂, hτ, hsj]
  · simp [F, A₁, A₂, hτ, hsi, hsj, hij.not_gt]
  · simp [F, A₁, A₂, hτ, hsi, hsj, hij.not_gt, hw.not_gt]

/-- **Invariance under the root reflection.** Let `η` be a function on pairs with
`η a d = η a b * η b d` for `a < b < d` and `η i j = 1`, where `i < j`. Then
`η (s p) (s q) = η p q` for `s = (i j)` and every positive root `(p, q) ≠ (i, j)` with
`s p < s q`. -/
theorem eta_swap {G : Type*} [CommMonoid G] {i j : Fin r} (hij : i < j) (η : Fin r → Fin r → G)
    (hηmul : ∀ a b d : Fin r, a < b → b < d → η a d = η a b * η b d) (hη1 : η i j = 1) :
    ∀ p q : Fin r, p < q → (p, q) ≠ (i, j) → Equiv.swap i j p < Equiv.swap i j q →
      η (Equiv.swap i j p) (Equiv.swap i j q) = η p q := by
  intro p q hpq hne hs
  have hsi : Equiv.swap i j i = j := Equiv.swap_apply_left i j
  have hsj : Equiv.swap i j j = i := Equiv.swap_apply_right i j
  by_cases hpi : p = i
  · rw [hpi] at hpq hne hs ⊢
    have hqi : q ≠ i := hpq.ne'
    have hqj : q ≠ j := fun h => hne (by rw [h])
    rw [hsi, Equiv.swap_apply_of_ne_of_ne hqi hqj] at hs ⊢
    rw [hηmul i j q hij hs, hη1, one_mul]
  by_cases hpj : p = j
  · rw [hpj] at hpq hne hs ⊢
    have hqi : q ≠ i := (hij.trans hpq).ne'
    have hqj : q ≠ j := hpq.ne'
    rw [hsj, Equiv.swap_apply_of_ne_of_ne hqi hqj] at hs ⊢
    rw [hηmul i j q hij hpq, hη1, one_mul]
  rw [Equiv.swap_apply_of_ne_of_ne hpi hpj] at hs ⊢
  by_cases hqi : q = i
  · rw [hqi] at hpq hne hs ⊢
    rw [hsi] at hs ⊢
    rw [hηmul p i j hpq hij, hη1, mul_one]
  by_cases hqj : q = j
  · rw [hqj] at hpq hne hs ⊢
    rw [hsj] at hs ⊢
    rw [hηmul p i j hs hij, hη1, mul_one]
  rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]

end Combinatorics

section Analysis

open Langlands.KazhdanPatterson.NormalizedConstantTerm

variable {r : ℕ}

theorem mem_inversions {w : Equiv.Perm (Fin r)} {p : Fin r × Fin r} :
    p ∈ Aubert.Support.inversions w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp [Aubert.Support.inversions]

/-- Two functions continuous at `x` that agree at points arbitrarily close to `x` agree at `x`. -/
theorem eq_of_frequently_eq {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : ∃ᶠ y in 𝓝 x, f y = g y) :
    f x = g x := by
  by_contra hne
  have hc : ContinuousAt (fun y => f y - g y) x := hf.sub hg
  have h2 : ∀ᶠ y in 𝓝 x, f y - g y ≠ 0 := hc.eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨y, hy1, hy2⟩ := (h.and_eventually h2).exists
  exact hy2 (sub_eq_zero.mpr hy1)

/-- Two functions continuous at `x` that agree near `x` on the intersection of an open dense set
and a dense set agree at `x`. -/
theorem eq_of_eventually_dense {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X}
    {D E : Set X} (hD : IsOpen D ∧ Dense D) (hE : Dense E)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ E → f y = g y) : f x = g x := by
  have hDE : Dense (D ∩ E) := hD.2.inter_of_isOpen_left hE hD.1
  have hfr : ∃ᶠ y in 𝓝 x, y ∈ D ∩ E :=
    mem_closure_iff_frequently.mp (by rw [hDE.closure_eq]; exact Set.mem_univ x)
  refine eq_of_frequently_eq hf hg ?_
  exact (hfr.and_eventually h).mono fun y hy => hy.2 hy.1.1 hy.1.2

/-- For a nonzero natural number `n` and `i ≠ j`, the complement of the root hyperplane
`n(νᵢ - νⱼ) = z₀` is dense. (For `n = 0` and `z₀ = 0` the complement is empty.) -/
theorem dense_root_ne (n : ℕ) (hn : n ≠ 0) {i j : Fin r} (hij : i ≠ j) (z₀ : ℂ) :
    Dense {ν : Fin r → ℂ | (n : ℂ) * (ν i - ν j) ≠ z₀} := by
  intro x
  set v := genericDirection r
  have hv : (n : ℂ) * (v i - v j) ≠ 0 := genericDirection_sub_ne_zero n hn (p := (i, j)) hij
  have ht : Tendsto (fun t : ℂ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℂ => x + t • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have he : ∀ t : ℂ, (n : ℂ) * ((x + t • v) i - (x + t • v) j) =
      (n : ℂ) * (x i - x j) + ((n : ℂ) * (v i - v j)) * t := fun t =>
    root_add_smul n (i, j) x v t
  by_cases ha : (n : ℂ) * (x i - x j) = z₀
  · filter_upwards [self_mem_nhdsWithin] with t ht0
    show (n : ℂ) * ((x + t • v) i - (x + t • v) j) ≠ z₀
    rw [he, ← ha]
    intro h
    have h' : ((n : ℂ) * (v i - v j)) * t = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact hv h1
    · exact ht0 h1
  · have hc : Continuous (fun t : ℂ => (n : ℂ) * (x i - x j) + ((n : ℂ) * (v i - v j)) * t) := by
      fun_prop
    have h0 := (hc.continuousAt (x := 0)).eventually_ne (by simpa using ha)
    filter_upwards [nhdsWithin_le_nhds h0] with t ht
    show (n : ℂ) * ((x + t • v) i - (x + t • v) j) ≠ z₀
    rw [he]
    exact ht

/-- If `g` is analytic at `φ x` and `φ` is continuous, then `g` is analytic at the point `φ ν`
for every `ν` near `x`. (The composition `g ∘ φ` need not be analytic.) -/
theorem eventually_analyticAt_comp {g : ℂ → ℂ} {φ : (Fin r → ℂ) → ℂ} (hφ : Continuous φ)
    {x : Fin r → ℂ} (h : AnalyticAt ℂ g (φ x)) : ∀ᶠ ν in 𝓝 x, AnalyticAt ℂ g (φ ν) :=
  (hφ.tendsto x).eventually h.eventually_analyticAt

/-- If each `φ p` is continuous and each `Λ p.1 p.2` (`p ∈ N`) is analytic at `φ p x`, then
`ν ↦ ∏_{p ∈ N} Λ p.1 p.2 (φ p ν)` is continuous at `x`. -/
theorem continuousAt_prod_comp (N : Finset (Fin r × Fin r)) (Λ : Fin r → Fin r → ℂ → ℂ)
    (φ : Fin r × Fin r → (Fin r → ℂ) → ℂ) (hφ : ∀ p, Continuous (φ p)) {x : Fin r → ℂ}
    (h : ∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (φ p x)) :
    ContinuousAt (fun ν => ∏ p ∈ N, Λ p.1 p.2 (φ p ν)) x :=
  tendsto_finsetProd N fun p hp =>
    ContinuousAt.comp (f := φ p) (g := Λ p.1 p.2) (h p hp).continuousAt (hφ p).continuousAt

theorem continuous_one_add_root (n : ℕ) (p : Fin r × Fin r) :
    Continuous (fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν p.1 - ν p.2)) := by fun_prop

theorem continuous_one_sub_root (n : ℕ) (p : Fin r × Fin r) :
    Continuous (fun ν : Fin r → ℂ => 1 - (n : ℂ) * (ν p.1 - ν p.2)) := by fun_prop

/-- **The regular case.** If all factors of the normalizing products over `N` are analytic at
`x ∈ S`, an identity `P(ν) M(ν) = Q(ν) h(ν)` on `D ∩ S` at points where the factors are analytic,
with `M = c` near `x` on the open dense set `D`, gives `P(x) c(x) = Q(x) h(x)`. -/
theorem prod_mul_eq_of_regular (n : ℕ) (N : Finset (Fin r × Fin r))
    (Λ Λ' : Fin r → Fin r → ℂ → ℂ) {S D : Set (Fin r → ℂ)} (hS : IsOpen S)
    (hD : IsOpen D ∧ Dense D) {M c h : (Fin r → ℂ) → ℂ} {x : Fin r → ℂ}
    (hx : x ∈ S) (hc : ContinuousAt c x) (hh : ContinuousAt h x)
    (hreg : ∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (x p.1 - x p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (x p.1 - x p.2)))
    (hM : ∀ᶠ ν in 𝓝 x, ν ∈ D → M ν = c ν)
    (hA : ∀ ν ∈ D, ν ∈ S →
      (∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ N, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν =
        (∏ p ∈ N, Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h ν) :
    (∏ p ∈ N, Λ p.1 p.2 (1 + n * (x p.1 - x p.2))) * c x =
      (∏ p ∈ N, Λ' p.1 p.2 (1 - n * (x p.1 - x p.2))) * h x := by
  have hP := continuousAt_prod_comp N Λ (fun p ν => 1 + (n : ℂ) * (ν p.1 - ν p.2))
    (continuous_one_add_root n) (fun p hp => (hreg p hp).1)
  have hQ := continuousAt_prod_comp N Λ' (fun p ν => 1 - (n : ℂ) * (ν p.1 - ν p.2))
    (continuous_one_sub_root n) (fun p hp => (hreg p hp).2)
  have hev : ∀ᶠ ν in 𝓝 x, ∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
      AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2)) := by
    rw [Filter.eventually_all_finset]
    intro p hp
    exact (eventually_analyticAt_comp (continuous_one_add_root n p) (hreg p hp).1).and
      (eventually_analyticAt_comp (continuous_one_sub_root n p) (hreg p hp).2)
  refine eq_of_eventually_dense (E := Set.univ) hD dense_univ (hP.mul hc) (hQ.mul hh) ?_
  filter_upwards [hev, hM, hS.mem_nhds hx] with ν hν hMν hSν hDν _
  simp only [Pi.mul_apply]
  rw [← hMν hDν]
  exact hA ν hDν hSν hν

/-- **The singular case.** Let `n` be a nonzero natural number, let `(i, j) ∈ N` and suppose
that, in the transverse variable
`δ = n(νᵢ - νⱼ) - z₀`, `δ Λ_{ij}(1 + z₀ + δ) = A(δ)` and `δ Λ'_{ij}(1 - z₀ - δ) = B(δ)` near `δ = 0`
with `A`, `B` analytic at `0` and `B(0) = -A(0) ≠ 0`. If the other factors are analytic at a
point `x ∈ S` of the hyperplane `n(xᵢ - xⱼ) = z₀`, an identity `P M = Q h` as in
`prod_mul_eq_of_regular` gives `P̃(x) c(x) = -Q̃(x) h(x)` for the products `P̃`, `Q̃` over
`N ∖ {(i, j)}`. -/
theorem prod_erase_mul_eq_neg_of_residue (n : ℕ) (hn : n ≠ 0) {i j : Fin r} (hij : i < j)
    (N : Finset (Fin r × Fin r)) (hα : (i, j) ∈ N)
    (Λ Λ' : Fin r → Fin r → ℂ → ℂ) {S D : Set (Fin r → ℂ)} (hS : IsOpen S)
    (hD : IsOpen D ∧ Dense D) {M c h : (Fin r → ℂ) → ℂ} {x : Fin r → ℂ} {z₀ : ℂ}
    (hx : x ∈ S) (hxz : (n : ℂ) * (x i - x j) = z₀) (hc : ContinuousAt c x)
    (hh : ContinuousAt h x)
    (hreg : ∀ p ∈ N.erase (i, j), AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (x p.1 - x p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (x p.1 - x p.2)))
    (hres : ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ A 0 ≠ 0 ∧ B 0 = -A 0 ∧
      ∀ᶠ δ in 𝓝[≠] (0 : ℂ),
        AnalyticAt ℂ (Λ i j) (1 + z₀ + δ) ∧ AnalyticAt ℂ (Λ' i j) (1 - z₀ - δ) ∧
        δ * Λ i j (1 + z₀ + δ) = A δ ∧ δ * Λ' i j (1 - z₀ - δ) = B δ)
    (hM : ∀ᶠ ν in 𝓝 x, ν ∈ D → M ν = c ν)
    (hA : ∀ ν ∈ D, ν ∈ S →
      (∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ N, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν =
        (∏ p ∈ N, Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h ν) :
    (∏ p ∈ N.erase (i, j), Λ p.1 p.2 (1 + n * (x p.1 - x p.2))) * c x =
      -((∏ p ∈ N.erase (i, j), Λ' p.1 p.2 (1 - n * (x p.1 - x p.2))) * h x) := by
  classical
  obtain ⟨A, B, hA0, hB0, hAne, hBA, hev⟩ := hres
  set δ : (Fin r → ℂ) → ℂ := fun ν => (n : ℂ) * (ν i - ν j) - z₀ with hδdef
  have hδc : Continuous δ := by rw [hδdef]; fun_prop
  have hδx : δ x = 0 := by simp [hδdef, hxz]
  have hP := continuousAt_prod_comp (N.erase (i, j)) Λ
    (fun p ν => 1 + (n : ℂ) * (ν p.1 - ν p.2)) (continuous_one_add_root n)
    (fun p hp => (hreg p hp).1)
  have hQ := continuousAt_prod_comp (N.erase (i, j)) Λ'
    (fun p ν => 1 - (n : ℂ) * (ν p.1 - ν p.2)) (continuous_one_sub_root n)
    (fun p hp => (hreg p hp).2)
  have hAδ : ContinuousAt (fun ν => A (δ ν)) x :=
    ContinuousAt.comp_of_eq hA0.continuousAt hδc.continuousAt hδx
  have hBδ : ContinuousAt (fun ν => B (δ ν)) x :=
    ContinuousAt.comp_of_eq hB0.continuousAt hδc.continuousAt hδx
  have hregev : ∀ᶠ ν in 𝓝 x, ∀ p ∈ N.erase (i, j),
      AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2)) := by
    rw [Filter.eventually_all_finset]
    intro p hp
    exact (eventually_analyticAt_comp (continuous_one_add_root n p) (hreg p hp).1).and
      (eventually_analyticAt_comp (continuous_one_sub_root n p) (hreg p hp).2)
  have hδev : ∀ᶠ ν in 𝓝 x, δ ν ≠ 0 →
      (AnalyticAt ℂ (Λ i j) (1 + z₀ + δ ν) ∧ AnalyticAt ℂ (Λ' i j) (1 - z₀ - δ ν) ∧
        δ ν * Λ i j (1 + z₀ + δ ν) = A (δ ν) ∧ δ ν * Λ' i j (1 - z₀ - δ ν) = B (δ ν)) := by
    have ht : Tendsto δ (𝓝 x) (𝓝 0) := by
      have := hδc.tendsto x
      rwa [hδx] at this
    exact ht.eventually (eventually_nhdsWithin_iff.mp hev)
  have key := eq_of_eventually_dense (E := {ν : Fin r → ℂ | (n : ℂ) * (ν i - ν j) ≠ z₀}) hD
    (dense_root_ne n hn hij.ne z₀) (hAδ.mul (hP.mul hc)) (hBδ.mul (hQ.mul hh)) ?_
  · simp only [Pi.mul_apply, hδx, hBA] at key
    apply mul_left_cancel₀ hAne
    linear_combination key
  · filter_upwards [hregev, hδev, hM, hS.mem_nhds hx] with ν hν hδν hMν hSν hDν hEν
    have hEν' : (n : ℂ) * (ν i - ν j) ≠ z₀ := hEν
    have hδne : δ ν ≠ 0 := by simp only [hδdef]; exact sub_ne_zero.mpr hEν'
    obtain ⟨han1, han2, he1, he2⟩ := hδν hδne
    have e1 : 1 + z₀ + δ ν = 1 + n * (ν i - ν j) := by simp only [hδdef]; ring
    have e2 : 1 - z₀ - δ ν = 1 - n * (ν i - ν j) := by simp only [hδdef]; ring
    rw [e1] at han1 he1
    rw [e2] at han2 he2
    have hall : ∀ p ∈ N, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2)) := by
      intro p hp
      by_cases hpα : p = (i, j)
      · subst hpα
        exact ⟨han1, han2⟩
      · exact hν p (Finset.mem_erase.mpr ⟨hpα, hp⟩)
    have hAν := hA ν hDν hSν hall
    rw [← Finset.mul_prod_erase N _ hα, ← Finset.mul_prod_erase N _ hα, hMν hDν] at hAν
    dsimp only at hAν
    simp only [Pi.mul_apply]
    rw [← he1, ← he2]
    linear_combination δ ν * hAν

/-- **The ratios of the normalizing factors.** Write `L_β = Λ_β(1 + z_β(x))` and
`L'_β = Λ'_β(1 - z_β(x))`, nonzero for all positive roots `β ≠ α = (i, j)`, and suppose that
`L_{sβ} = L_β`, `L'_{sβ} = L'_β` whenever `s = (i j)` keeps `β` positive, and
`L'_{ik} = L_{kj}`, `L'_{kj} = L_{ik}` for `i < k < j`. If `α ∈ N(w)`, the ratios `L'/L` have the
same product over `N(w) ∖ {α}` and over `N(w s)`; the statement is cross-multiplied. -/
theorem prod_ratio_cross (n : ℕ) {i j : Fin r} (hij : i < j) (w : Equiv.Perm (Fin r))
    (hw : w j < w i) (Λ Λ' : Fin r → Fin r → ℂ → ℂ) (x : Fin r → ℂ)
    (hgood : ∀ p : Fin r × Fin r, p.1 < p.2 → p ≠ (i, j) →
      (AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (x p.1 - x p.2)) ∧
        Λ p.1 p.2 (1 + n * (x p.1 - x p.2)) ≠ 0) ∧
      (AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (x p.1 - x p.2)) ∧
        Λ' p.1 p.2 (1 - n * (x p.1 - x p.2)) ≠ 0))
    (hsym : ∀ p q : Fin r, p < q → (p, q) ≠ (i, j) →
      Equiv.swap i j p < Equiv.swap i j q →
      (AnalyticAt ℂ (Λ (Equiv.swap i j p) (Equiv.swap i j q))
          (1 + n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) →
        AnalyticAt ℂ (Λ p q) (1 + n * (x p - x q)) →
        Λ (Equiv.swap i j p) (Equiv.swap i j q)
          (1 + n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) =
          Λ p q (1 + n * (x p - x q))) ∧
      (AnalyticAt ℂ (Λ' (Equiv.swap i j p) (Equiv.swap i j q))
          (1 - n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) →
        AnalyticAt ℂ (Λ' p q) (1 - n * (x p - x q)) →
        Λ' (Equiv.swap i j p) (Equiv.swap i j q)
          (1 - n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) =
          Λ' p q (1 - n * (x p - x q))))
    (hpair : ∀ k : Fin r, i < k → k < j →
      (AnalyticAt ℂ (Λ' i k) (1 - n * (x i - x k)) →
        AnalyticAt ℂ (Λ k j) (1 + n * (x k - x j)) →
        Λ' i k (1 - n * (x i - x k)) = Λ k j (1 + n * (x k - x j))) ∧
      (AnalyticAt ℂ (Λ' k j) (1 - n * (x k - x j)) →
        AnalyticAt ℂ (Λ i k) (1 + n * (x i - x k)) →
        Λ' k j (1 - n * (x k - x j)) = Λ i k (1 + n * (x i - x k)))) :
    (∏ p ∈ (Aubert.Support.inversions w).erase (i, j), Λ' p.1 p.2 (1 - n * (x p.1 - x p.2))) *
        (∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ p.1 p.2 (1 + n * (x p.1 - x p.2))) =
      (∏ p ∈ (Aubert.Support.inversions w).erase (i, j), Λ p.1 p.2 (1 + n * (x p.1 - x p.2))) *
        (∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ' p.1 p.2 (1 - n * (x p.1 - x p.2))) := by
  classical
  let L : Fin r × Fin r → ℂ := fun p => Λ p.1 p.2 (1 + n * (x p.1 - x p.2))
  let L' : Fin r × Fin r → ℂ := fun p => Λ' p.1 p.2 (1 - n * (x p.1 - x p.2))
  let R : Fin r × Fin r → ℂ := fun p => L' p / L p
  have hR0 : ∀ p : Fin r × Fin r, p.1 < p.2 → p ≠ (i, j) → R p ≠ 0 := fun p hp hpα =>
    div_ne_zero (hgood p hp hpα).2.2 (hgood p hp hpα).1.2
  let U : Fin r × Fin r → ℂˣ := fun p => if h : R p = 0 then 1 else Units.mk0 (R p) h
  have hU : ∀ p : Fin r × Fin r, p.1 < p.2 → p ≠ (i, j) → (U p : ℂ) = R p := by
    intro p hp hpα
    simp [U, hR0 p hp hpα]
  have hsi : Equiv.swap i j i = j := Equiv.swap_apply_left i j
  have hsj : Equiv.swap i j j = i := Equiv.swap_apply_right i j
  have h1 : ∀ p q : Fin r, p < q → (p, q) ≠ (i, j) → Equiv.swap i j p < Equiv.swap i j q →
      U (Equiv.swap i j p, Equiv.swap i j q) = U (p, q) := by
    intro p q hpq hpα hs
    have hsα : (Equiv.swap i j p, Equiv.swap i j q) ≠ (i, j) := by
      intro h
      have h1 : Equiv.swap i j p = i := congrArg Prod.fst h
      have h2 : Equiv.swap i j q = j := congrArg Prod.snd h
      have hp : p = j := by rw [← Equiv.swap_apply_self i j p, h1, hsi]
      have hq : q = i := by rw [← Equiv.swap_apply_self i j q, h2, hsj]
      rw [hp, hq] at hpq
      exact absurd hpq hij.not_gt
    have g1 := hgood (Equiv.swap i j p, Equiv.swap i j q) hs hsα
    have g2 := hgood (p, q) hpq hpα
    have hL := (hsym p q hpq hpα hs).1 g1.1.1 g2.1.1
    have hL' := (hsym p q hpq hpα hs).2 g1.2.1 g2.2.1
    have hReq : R (Equiv.swap i j p, Equiv.swap i j q) = R (p, q) := by
      simp only [R, L, L']
      rw [hL, hL']
    apply Units.ext
    rw [hU _ hs hsα, hU _ hpq hpα, hReq]
  have h2 : ∀ k : Fin r, i < k → k < j → U (i, k) * U (k, j) = 1 := by
    intro k hik hkj
    have hikα : (i, k) ≠ (i, j) := fun h => hkj.ne (congrArg Prod.snd h)
    have hkjα : (k, j) ≠ (i, j) := fun h => hik.ne' (congrArg Prod.fst h)
    have g1 := hgood (i, k) hik hikα
    have g2 := hgood (k, j) hkj hkjα
    have e1 := (hpair k hik hkj).1 g1.2.1 g2.1.1
    have e2 := (hpair k hik hkj).2 g2.2.1 g1.1.1
    apply Units.ext
    rw [Units.val_mul, hU _ hik hikα, hU _ hkj hkjα, Units.val_one]
    simp only [R, L, L']
    rw [e1, e2]
    have a1 := g1.1.2
    have a2 := g2.1.2
    field_simp
  have key := prod_inversions_erase_eq hij w hw U h1 h2
  have key' := congrArg Units.val key
  rw [Units.coe_prod, Units.coe_prod] at key'
  have hαws : (i, j) ∉ Aubert.Support.inversions (w * Equiv.swap i j) := by
    rw [mem_inversions]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hsi, hsj]
    exact fun h => absurd h.2 hw.not_gt
  have hE1 : ∀ p ∈ (Aubert.Support.inversions w).erase (i, j), p.1 < p.2 ∧ p ≠ (i, j) := fun p hp =>
    ⟨(mem_inversions.mp (Finset.mem_of_mem_erase hp)).1, Finset.ne_of_mem_erase hp⟩
  have hE2 : ∀ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), p.1 < p.2 ∧ p ≠ (i, j) := fun p hp =>
    ⟨(mem_inversions.mp hp).1, fun h => hαws (h ▸ hp)⟩
  have k1 : ∏ p ∈ (Aubert.Support.inversions w).erase (i, j), (U p : ℂ) =
      ∏ p ∈ (Aubert.Support.inversions w).erase (i, j), R p :=
    Finset.prod_congr rfl fun p hp => hU p (hE1 p hp).1 (hE1 p hp).2
  have k2 : ∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), (U p : ℂ) =
      ∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), R p :=
    Finset.prod_congr rfl fun p hp => hU p (hE2 p hp).1 (hE2 p hp).2
  have key'' : ∏ p ∈ (Aubert.Support.inversions w).erase (i, j), R p =
      ∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), R p := by
    rw [← k1, ← k2]
    exact key'
  simp only [R, Finset.prod_div_distrib] at key''
  have n1 : ∏ p ∈ (Aubert.Support.inversions w).erase (i, j), L p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hgood p (hE1 p hp).1 (hE1 p hp).2).1.2
  have n2 : ∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), L p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hgood p (hE2 p hp).1 (hE2 p hp).2).1.2
  rw [div_eq_div_iff n1 n2] at key''
  simp only [L, L'] at key''
  linear_combination key''

/-- **The pairing at a generic point of the divisor.** Let `n` be a nonzero natural number. At a
point `x ∈ S` of the hyperplane `n(xᵢ - xⱼ) = z₀` at which the factors of all positive roots
other than `α = (i, j)` are analytic and nonzero, the identities for `w` (with `α ∈ N(w)`) and for `w s`, the residue datum of `α`, the
ratio relations and `H₁(x) h₁(x) = H₂(x) h₂(x)` give `H₁(x) c₁(x) + H₂(x) c₂(x) = 0`. -/
theorem pairing_at_good_point (n : ℕ) (hn : n ≠ 0) {i j : Fin r} (hij : i < j)
    (w : Equiv.Perm (Fin r)) (hw : w j < w i) (Λ Λ' : Fin r → Fin r → ℂ → ℂ)
    {S : Set (Fin r → ℂ)} (hS : IsOpen S)
    {M₁ M₂ h₁ h₂ H₁ H₂ c₁ c₂ : (Fin r → ℂ) → ℂ} {D₁ D₂ : Set (Fin r → ℂ)}
    (hD₁ : IsOpen D₁ ∧ Dense D₁) (hD₂ : IsOpen D₂ ∧ Dense D₂) {z₀ : ℂ}
    (hA₁ : ∀ ν ∈ D₁, ν ∈ S →
      (∀ p ∈ Aubert.Support.inversions w, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ Aubert.Support.inversions w, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M₁ ν =
        (∏ p ∈ Aubert.Support.inversions w, Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h₁ ν)
    (hA₂ : ∀ ν ∈ D₂, ν ∈ S →
      (∀ p ∈ Aubert.Support.inversions (w * Equiv.swap i j),
        AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M₂ ν =
        (∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h₂ ν)
    (hres : ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ A 0 ≠ 0 ∧ B 0 = -A 0 ∧
      ∀ᶠ δ in 𝓝[≠] (0 : ℂ),
        AnalyticAt ℂ (Λ i j) (1 + z₀ + δ) ∧ AnalyticAt ℂ (Λ' i j) (1 - z₀ - δ) ∧
        δ * Λ i j (1 + z₀ + δ) = A δ ∧ δ * Λ' i j (1 - z₀ - δ) = B δ)
    {x : Fin r → ℂ} (hx : x ∈ S) (hxz : (n : ℂ) * (x i - x j) = z₀)
    (hc₁ : ContinuousAt c₁ x) (hc₂ : ContinuousAt c₂ x)
    (hh₁ : ContinuousAt h₁ x) (hh₂ : ContinuousAt h₂ x)
    (hM₁ : ∀ᶠ ν in 𝓝 x, ν ∈ D₁ → M₁ ν = c₁ ν) (hM₂ : ∀ᶠ ν in 𝓝 x, ν ∈ D₂ → M₂ ν = c₂ ν)
    (hgood : ∀ p : Fin r × Fin r, p.1 < p.2 → p ≠ (i, j) →
      (AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (x p.1 - x p.2)) ∧
        Λ p.1 p.2 (1 + n * (x p.1 - x p.2)) ≠ 0) ∧
      (AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (x p.1 - x p.2)) ∧
        Λ' p.1 p.2 (1 - n * (x p.1 - x p.2)) ≠ 0))
    (hsym : ∀ p q : Fin r, p < q → (p, q) ≠ (i, j) →
      Equiv.swap i j p < Equiv.swap i j q →
      (AnalyticAt ℂ (Λ (Equiv.swap i j p) (Equiv.swap i j q))
          (1 + n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) →
        AnalyticAt ℂ (Λ p q) (1 + n * (x p - x q)) →
        Λ (Equiv.swap i j p) (Equiv.swap i j q)
          (1 + n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) =
          Λ p q (1 + n * (x p - x q))) ∧
      (AnalyticAt ℂ (Λ' (Equiv.swap i j p) (Equiv.swap i j q))
          (1 - n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) →
        AnalyticAt ℂ (Λ' p q) (1 - n * (x p - x q)) →
        Λ' (Equiv.swap i j p) (Equiv.swap i j q)
          (1 - n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) =
          Λ' p q (1 - n * (x p - x q))))
    (hpair : ∀ k : Fin r, i < k → k < j →
      (AnalyticAt ℂ (Λ' i k) (1 - n * (x i - x k)) →
        AnalyticAt ℂ (Λ k j) (1 + n * (x k - x j)) →
        Λ' i k (1 - n * (x i - x k)) = Λ k j (1 + n * (x k - x j))) ∧
      (AnalyticAt ℂ (Λ' k j) (1 - n * (x k - x j)) →
        AnalyticAt ℂ (Λ i k) (1 + n * (x i - x k)) →
        Λ' k j (1 - n * (x k - x j)) = Λ i k (1 + n * (x i - x k))))
    (hB : H₁ x * h₁ x = H₂ x * h₂ x) :
    H₁ x * c₁ x + H₂ x * c₂ x = 0 := by
  classical
  have hsi : Equiv.swap i j i = j := Equiv.swap_apply_left i j
  have hsj : Equiv.swap i j j = i := Equiv.swap_apply_right i j
  have hαN : (i, j) ∈ Aubert.Support.inversions w := mem_inversions.mpr ⟨hij, hw⟩
  have hαws : (i, j) ∉ Aubert.Support.inversions (w * Equiv.swap i j) := by
    rw [mem_inversions]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hsi, hsj]
    exact fun h => absurd h.2 hw.not_gt
  have hE1 : ∀ p ∈ (Aubert.Support.inversions w).erase (i, j), p.1 < p.2 ∧ p ≠ (i, j) := fun p hp =>
    ⟨(mem_inversions.mp (Finset.mem_of_mem_erase hp)).1, Finset.ne_of_mem_erase hp⟩
  have hE2 : ∀ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), p.1 < p.2 ∧ p ≠ (i, j) := fun p hp =>
    ⟨(mem_inversions.mp hp).1, fun h => hαws (h ▸ hp)⟩
  have e1 := prod_erase_mul_eq_neg_of_residue n hn hij (Aubert.Support.inversions w) hαN Λ Λ' hS hD₁ hx hxz
    hc₁ hh₁ (fun p hp => ⟨(hgood p (hE1 p hp).1 (hE1 p hp).2).1.1,
      (hgood p (hE1 p hp).1 (hE1 p hp).2).2.1⟩) hres hM₁ hA₁
  have e2 := prod_mul_eq_of_regular n (Aubert.Support.inversions (w * Equiv.swap i j)) Λ Λ' hS hD₂ hx hc₂ hh₂
    (fun p hp => ⟨(hgood p (hE2 p hp).1 (hE2 p hp).2).1.1,
      (hgood p (hE2 p hp).1 (hE2 p hp).2).2.1⟩) hM₂ hA₂
  have e3 := prod_ratio_cross n hij w hw Λ Λ' x hgood hsym hpair
  set a := ∏ p ∈ (Aubert.Support.inversions w).erase (i, j), Λ p.1 p.2 (1 + n * (x p.1 - x p.2)) with ha
  set b := ∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ p.1 p.2 (1 + n * (x p.1 - x p.2)) with hb
  set q₁ := ∏ p ∈ (Aubert.Support.inversions w).erase (i, j), Λ' p.1 p.2 (1 - n * (x p.1 - x p.2)) with hq₁
  set q₂ := ∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ' p.1 p.2 (1 - n * (x p.1 - x p.2))
    with hq₂
  have na : a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hgood p (hE1 p hp).1 (hE1 p hp).2).1.2
  have nb : b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hgood p (hE2 p hp).1 (hE2 p hp).2).1.2
  apply mul_left_cancel₀ (mul_ne_zero na nb)
  linear_combination (b * H₁ x) * e1 + (a * H₂ x) * e2 - (H₁ x * h₁ x) * e3 - (a * q₂) * hB

/-- **The pairing on a root divisor, abstract form.** Let `n` be a nonzero natural number (the
scale in `z_β(ν) = n(ν_p - ν_q)`; for `n = 0` the conclusion can fail), let `α = (i, j)`, `i < j`,
`s = (i j)` and `w` a permutation with `α ∈ N(w)`. Let `Λ_β`, `Λ'_β` (positive roots `β`) be
meromorphic on `ℂ` and not identically zero near any point. Let `ν₁` lie in the open set `S`, put
`z₀ = n(ν₁ᵢ - ν₁ⱼ)`, and suppose:

* `P_w M₁ = Q_w h₁` and `P_{ws} M₂ = Q_{ws} h₂` on `D₁ ∩ S` and `D₂ ∩ S` (`D₁`, `D₂` open dense)
  wherever the factors are analytic, where `P_u = ∏_{β ∈ N(u)} Λ_β(1 + z_β)` and
  `Q_u = ∏_{β ∈ N(u)} Λ'_β(1 - z_β)`, with `h₁`, `h₂` continuous on `S`;
* `H₁ h₁ = H₂ h₂` on `S ∩ {z_α = z₀}`, with `H₁`, `H₂` continuous;
* the residue datum of `α` at `z₀` (as in `prod_erase_mul_eq_neg_of_residue`);
* the ratio relations of `prod_ratio_cross` at every point of `{z_α = z₀}`;
* `M₁ = c₁` and `M₂ = c₂` near `ν₁` on `D₁` and `D₂`, with `c₁`, `c₂` analytic at `ν₁`.

Then `H₁(ν₁) c₁(ν₁) + H₂(ν₁) c₂(ν₁) = 0`. -/
theorem divisor_pairing_core (n : ℕ) (hn : n ≠ 0) {i j : Fin r} (hij : i < j)
    (w : Equiv.Perm (Fin r)) (hw : w j < w i) (Λ Λ' : Fin r → Fin r → ℂ → ℂ)
    (hΛm : ∀ p q : Fin r, p < q → MeromorphicOn (Λ p q) Set.univ)
    (hΛ'm : ∀ p q : Fin r, p < q → MeromorphicOn (Λ' p q) Set.univ)
    (hΛ0 : ∀ p q : Fin r, p < q → ∀ a, ¬ ∀ᶠ s in 𝓝[≠] a, Λ p q s = 0)
    (hΛ'0 : ∀ p q : Fin r, p < q → ∀ a, ¬ ∀ᶠ s in 𝓝[≠] a, Λ' p q s = 0)
    {S : Set (Fin r → ℂ)} (hS : IsOpen S) {ν₁ : Fin r → ℂ} (hν₁ : ν₁ ∈ S)
    {M₁ M₂ h₁ h₂ H₁ H₂ c₁ c₂ : (Fin r → ℂ) → ℂ} {D₁ D₂ : Set (Fin r → ℂ)}
    (hD₁ : IsOpen D₁ ∧ Dense D₁) (hD₂ : IsOpen D₂ ∧ Dense D₂)
    (hh₁ : ContinuousOn h₁ S) (hh₂ : ContinuousOn h₂ S)
    (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    (hA₁ : ∀ ν ∈ D₁, ν ∈ S →
      (∀ p ∈ Aubert.Support.inversions w, AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ Aubert.Support.inversions w, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M₁ ν =
        (∏ p ∈ Aubert.Support.inversions w, Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h₁ ν)
    (hA₂ : ∀ ν ∈ D₂, ν ∈ S →
      (∀ p ∈ Aubert.Support.inversions (w * Equiv.swap i j),
        AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M₂ ν =
        (∏ p ∈ Aubert.Support.inversions (w * Equiv.swap i j), Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h₂ ν)
    (hB : ∀ ν ∈ S, (n : ℂ) * (ν i - ν j) = n * (ν₁ i - ν₁ j) → H₁ ν * h₁ ν = H₂ ν * h₂ ν)
    (hres : ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ A 0 ≠ 0 ∧ B 0 = -A 0 ∧
      ∀ᶠ δ in 𝓝[≠] (0 : ℂ),
        AnalyticAt ℂ (Λ i j) (1 + n * (ν₁ i - ν₁ j) + δ) ∧
        AnalyticAt ℂ (Λ' i j) (1 - n * (ν₁ i - ν₁ j) - δ) ∧
        δ * Λ i j (1 + n * (ν₁ i - ν₁ j) + δ) = A δ ∧
        δ * Λ' i j (1 - n * (ν₁ i - ν₁ j) - δ) = B δ)
    (hsym : ∀ x : Fin r → ℂ, (n : ℂ) * (x i - x j) = n * (ν₁ i - ν₁ j) →
      ∀ p q : Fin r, p < q → (p, q) ≠ (i, j) →
      Equiv.swap i j p < Equiv.swap i j q →
      (AnalyticAt ℂ (Λ (Equiv.swap i j p) (Equiv.swap i j q))
          (1 + n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) →
        AnalyticAt ℂ (Λ p q) (1 + n * (x p - x q)) →
        Λ (Equiv.swap i j p) (Equiv.swap i j q)
          (1 + n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) =
          Λ p q (1 + n * (x p - x q))) ∧
      (AnalyticAt ℂ (Λ' (Equiv.swap i j p) (Equiv.swap i j q))
          (1 - n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) →
        AnalyticAt ℂ (Λ' p q) (1 - n * (x p - x q)) →
        Λ' (Equiv.swap i j p) (Equiv.swap i j q)
          (1 - n * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) =
          Λ' p q (1 - n * (x p - x q))))
    (hpair : ∀ x : Fin r → ℂ, (n : ℂ) * (x i - x j) = n * (ν₁ i - ν₁ j) →
      ∀ k : Fin r, i < k → k < j →
      (AnalyticAt ℂ (Λ' i k) (1 - n * (x i - x k)) →
        AnalyticAt ℂ (Λ k j) (1 + n * (x k - x j)) →
        Λ' i k (1 - n * (x i - x k)) = Λ k j (1 + n * (x k - x j))) ∧
      (AnalyticAt ℂ (Λ' k j) (1 - n * (x k - x j)) →
        AnalyticAt ℂ (Λ i k) (1 + n * (x i - x k)) →
        Λ' k j (1 - n * (x k - x j)) = Λ i k (1 + n * (x i - x k))))
    (hc₁ : AnalyticAt ℂ c₁ ν₁) (hc₂ : AnalyticAt ℂ c₂ ν₁)
    (hM₁ : ∀ᶠ ν in 𝓝 ν₁, ν ∈ D₁ → M₁ ν = c₁ ν) (hM₂ : ∀ᶠ ν in 𝓝 ν₁, ν ∈ D₂ → M₂ ν = c₂ ν) :
    H₁ ν₁ * c₁ ν₁ + H₂ ν₁ * c₂ ν₁ = 0 := by
  classical
  set v : Fin r → ℂ := divisorDirection (i, j) with hvdef
  have hline : Tendsto (fun t : ℂ => ν₁ + t • v) (𝓝[≠] 0) (𝓝 ν₁) := by
    have hc : Continuous (fun t : ℂ => ν₁ + t • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hz : ∀ t : ℂ, (n : ℂ) * ((ν₁ + t • v) i - (ν₁ + t • v) j) = n * (ν₁ i - ν₁ j) := by
    intro t
    have h0 : v i - v j = 0 := divisorDirection_sub_self (i, j) hij
    have := root_add_smul n (i, j) ν₁ v t
    simp only at this
    rw [this, h0]
    ring
  have hFc : ContinuousAt (fun ν => H₁ ν * c₁ ν + H₂ ν * c₂ ν) ν₁ :=
    (hH₁.continuousAt.mul hc₁.continuousAt).add (hH₂.continuousAt.mul hc₂.continuousAt)
  refine eq_zero_of_eventually_line (F := fun ν => H₁ ν * c₁ ν + H₂ ν * c₂ ν) (ν := ν₁) (v := v)
    hFc ?_
  have e_S := hline.eventually (hS.mem_nhds hν₁)
  have e_c₁ := hline.eventually hc₁.eventually_analyticAt
  have e_c₂ := hline.eventually hc₂.eventually_analyticAt
  have e_M₁ := hline.eventually hM₁.eventually_nhds
  have e_M₂ := hline.eventually hM₂.eventually_nhds
  have e_good : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ p ∈ (posRoots r).erase (i, j),
      (AnalyticAt ℂ (Λ p.1 p.2) (1 + n * ((ν₁ + t • v) p.1 - (ν₁ + t • v) p.2)) ∧
        Λ p.1 p.2 (1 + n * ((ν₁ + t • v) p.1 - (ν₁ + t • v) p.2)) ≠ 0) ∧
      (AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * ((ν₁ + t • v) p.1 - (ν₁ + t • v) p.2)) ∧
        Λ' p.1 p.2 (1 - n * ((ν₁ + t • v) p.1 - (ν₁ + t • v) p.2)) ≠ 0) := by
    rw [Filter.eventually_all_finset]
    intro p hp
    obtain ⟨hpα, hp'⟩ := Finset.mem_erase.mp hp
    have hp1 : p.1 < p.2 := mem_posRoots.mp hp'
    have hv1 : (n : ℂ) * (v p.1 - v p.2) ≠ 0 :=
      divisorDirection_sub_ne_zero n hn (p := (i, j)) hij hp1 hpα
    have hv2 : (n : ℂ) * (v (p.2, p.1).1 - v (p.2, p.1).2) ≠ 0 := by
      have e : (n : ℂ) * (v (p.2, p.1).1 - v (p.2, p.1).2) = -((n : ℂ) * (v p.1 - v p.2)) := by
        simp only
        ring
      rw [e]
      exact neg_ne_zero.mpr hv1
    have h1 := eventually_root_line n p ν₁ v hv1 1 (hΛm p.1 p.2 hp1) (hΛ0 p.1 p.2 hp1)
    have h2 := eventually_root_line n (p.2, p.1) ν₁ v hv2 1 (hΛ'm p.1 p.2 hp1)
      (hΛ'0 p.1 p.2 hp1)
    filter_upwards [h1, h2] with t ht1 ht2
    have e : (1 : ℂ) + n * ((ν₁ + t • v) (p.2, p.1).1 - (ν₁ + t • v) (p.2, p.1).2) =
        1 - n * ((ν₁ + t • v) p.1 - (ν₁ + t • v) p.2) := by
      simp only
      ring
    rw [e] at ht2
    exact ⟨ht1, ht2⟩
  filter_upwards [e_S, e_c₁, e_c₂, e_M₁, e_M₂, e_good] with t hSt hc₁t hc₂t hM₁t hM₂t hgt
  refine pairing_at_good_point n hn hij w hw Λ Λ' hS hD₁ hD₂ hA₁ hA₂ hres hSt (hz t)
    hc₁t.continuousAt hc₂t.continuousAt (hh₁.continuousAt (hS.mem_nhds hSt))
    (hh₂.continuousAt (hS.mem_nhds hSt)) hM₁t hM₂t ?_ (hsym _ (hz t)) (hpair _ (hz t))
    (hB _ hSt (hz t))
  intro p hp hpα
  exact hgt p (Finset.mem_erase.mpr ⟨hpα, mem_posRoots.mpr hp⟩)

end Analysis

end Langlands.KazhdanPatterson.DivisorPairing
