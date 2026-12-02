import Langlands.Geometry.Building.PositiveDepth.GeneralLinear.DepthLattice

/-!
# Counting positive-depth quotients from depth groups and root values

This module turns the description of a filtration `H_r` of a group by the depth groups `M_r` of
`GL_N(F)` (`Langlands.Geometry.Building.PositiveDepth.GeneralLinear.DepthLattice`) into the
cardinalities of the quotients `H_r / H_s` and `H_r / H_{r+}`. The setup uses an injective
homomorphism `φ : G → GL_N(F)` with `φ(H_r) = M_r` for the weights `y` at positive depth, and a
set `Ψ` whose values under `val` are the numbers `y_k - y_l + m` with `k ≠ l` and `m ∈ ℤ`.
For `r ≤ s`, the hypothesis `hcount` equates the number of elements of `Ψ` with value in `[r, s)`
to the number of these triples `(k, l, m)` whose value lies in that interval. Triples with
coincident values contribute separately. For `GL_N`, `H_r` is `P_{x,r}`, `Ψ` is the affine-root
set and `val ψ = ψ(x)`.

Write `q = Nat.card 𝓀[F]`. For `0 < r ≤ s`, `card_quotient_eq_of_depthGroup` computes
`|H_r / H_s| = q^(∑_{k,l} (depthExponent y s k l - depthExponent y r k l).toNat)`.
In `positiveDepth_card_assembly`, `sum_depthExponent_sub` separates the diagonal terms and
`hcount` converts the off-diagonal sum to the interval count, giving
`|H_r / H_s| = q^(N (⌈s⌉₊ - ⌈r⌉₊) + #{ψ ∈ Ψ | r ≤ val ψ < s})`.
The lemma `exists_plus_eq` gives `H_{r+} = H_{s₀}` for some `s₀ > r` with no value in `(r, s₀)`.
The assembly uses this endpoint to obtain the graded quotient formulas of
`GeneralLinearPositiveDepthStatement` in the same abstract setting.
-/

noncomputable section

universe u v w

open scoped NNReal ValuativeRel

namespace Langlands.Geometry.Building.GeneralLinearPositiveDepth

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

/-- Splitting the exponent of `|L_r / L_s|` into its diagonal and off-diagonal parts. -/
theorem sum_depthExponent_sub (y : Fin N → ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∑ k, ∑ l, (depthExponent y s k l - depthExponent y r k l).toNat =
      N * (⌈s⌉₊ - ⌈r⌉₊) +
        ∑ k, ∑ l, if k = l then 0 else (⌈s - (y k - y l)⌉ - ⌈r - (y k - y l)⌉).toNat := by
  have hdiag : ∀ k : Fin N, (depthExponent y s k k - depthExponent y r k k).toNat =
      ⌈s⌉₊ - ⌈r⌉₊ := by
    intro k
    simp only [depthExponent, sub_self, sub_zero]
    have h1 := Int.natCast_ceil_eq_ceil hr
    have h2 := Int.natCast_ceil_eq_ceil (hr.trans hrs)
    have h3 : ⌈r⌉ ≤ ⌈s⌉ := Int.ceil_mono hrs
    omega
  have hsplit : ∀ k : Fin N, ∑ l, (depthExponent y s k l - depthExponent y r k l).toNat =
      (⌈s⌉₊ - ⌈r⌉₊) + ∑ l, if k = l then 0 else
        (⌈s - (y k - y l)⌉ - ⌈r - (y k - y l)⌉).toNat := by
    intro k
    rw [← hdiag k]
    have hpt : ∀ l, (depthExponent y s k l - depthExponent y r k l).toNat =
        (if k = l then (depthExponent y s k l - depthExponent y r k l).toNat else 0) +
          (if k = l then 0 else (⌈s - (y k - y l)⌉ - ⌈r - (y k - y l)⌉).toNat) := by
      intro l
      split_ifs <;> simp [depthExponent]
    rw [Finset.sum_congr rfl fun l _ => hpt l, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable {G : Type v} [Group G]

/-- `|H_r / H_s|` from the depth groups: the index of `M_s` in `M_r`. -/
theorem card_quotient_eq_of_depthGroup (φ : G →* GL (Fin N) F) (hφ : Function.Injective φ)
    (H : ℝ≥0 → Subgroup G) (y : Fin N → ℝ)
    (hH : ∀ (r : ℝ≥0) (hr : 0 < (r : ℝ)), (H r).map φ = depthGroup y hr) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) :
    Nat.card (H r ⧸ (H s).subgroupOf (H r)) =
      Nat.card 𝓀[F] ^ ∑ k, ∑ l, (depthExponent y s k l - depthExponent y r k l).toNat := by
  have hr' : 0 < (r : ℝ) := hr
  have hs' : 0 < (s : ℝ) := lt_of_lt_of_le hr' (NNReal.coe_le_coe.2 hrs)
  change (H s).relIndex (H r) = _
  rw [← Subgroup.relIndex_map_map_of_injective _ _ hφ, hH s hs', hH r hr']
  change Nat.card (depthGroup (F := F) y hr' ⧸
    (depthGroup (F := F) y hs').subgroupOf (depthGroup y hr')) = _
  rw [card_depthGroup_quotient y hr' (NNReal.coe_le_coe.2 hrs),
    card_depthLattice_quotient y (NNReal.coe_le_coe.2 hrs)]

variable {α : Type w}

/-- **The strict-depth group.** Under the hypotheses of `positiveDepth_card_assembly`, for every
`r` there is `s₀ > r` with `H_{r+} = H_{s₀}`, `⌈s₀⌉ = ⌊r⌋ + 1`, and no value `val ψ` in
`(r, s₀)`. -/
theorem exists_plus_eq (φ : G →* GL (Fin N) F) (hφ : Function.Injective φ)
    (H Hplus : ℝ≥0 → Subgroup G) (hplus : ∀ r, Hplus r = ⨆ (s : ℝ≥0) (_ : r < s), H s)
    (y : Fin N → ℝ) (hH : ∀ (r : ℝ≥0) (hr : 0 < (r : ℝ)), (H r).map φ = depthGroup y hr)
    (Ψ : Set α) (val : α → ℝ)
    (hval : ∀ ψ ∈ Ψ, ∃ k l, k ≠ l ∧ ∃ m : ℤ, val ψ = y k - y l + m) (r : ℝ≥0) :
    ∃ s₀ : ℝ≥0, r < s₀ ∧ Hplus r = H s₀ ∧ ⌈(s₀ : ℝ)⌉ = ⌊(r : ℝ)⌋ + 1 ∧
      {ψ | ψ ∈ Ψ ∧ (r : ℝ) ≤ val ψ ∧ val ψ < s₀} = {ψ | ψ ∈ Ψ ∧ val ψ = r} := by
  classical
  let g : Fin N → Fin N → ℝ := fun k l =>
    ⌊(r : ℝ) - (y k - y l)⌋ + 1 - ((r : ℝ) - (y k - y l))
  have hgpos : ∀ k l, 0 < g k l := fun k l => by
    have := Int.lt_floor_add_one ((r : ℝ) - (y k - y l))
    simp only [g]
    linarith
  let S : Finset ℝ := insert 1 (insert (⌊(r : ℝ)⌋ + 1 - (r : ℝ))
    (Finset.univ.image fun p : Fin N × Fin N => g p.1 p.2))
  have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := S.min' hSne
  have hδ : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact one_pos
    rcases Finset.mem_insert.1 hz with rfl | hz
    · have := Int.lt_floor_add_one (r : ℝ)
      linarith
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
      exact hgpos p.1 p.2
  have hδg : ∀ k l, δ ≤ g k l := fun k l =>
    S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩)))
  have hδ0 : δ ≤ ⌊(r : ℝ)⌋ + 1 - (r : ℝ) :=
    S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hδ1 : δ ≤ 1 := S.min'_le _ (Finset.mem_insert_self _ _)
  let s₀ : ℝ≥0 := r + Real.toNNReal (δ / 2)
  have hs₀ : (s₀ : ℝ) = r + δ / 2 := by
    simp only [s₀, NNReal.coe_add, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ δ / 2)]
  have hrs₀ : r < s₀ := by
    rw [← NNReal.coe_lt_coe, hs₀]
    linarith
  -- the exponents are constant on `(r, s₀]`
  have hceil : ∀ (t : ℝ), (r : ℝ) < t → t ≤ s₀ → ∀ c : ℝ,
      δ ≤ ⌊(r : ℝ) - c⌋ + 1 - ((r : ℝ) - c) → ⌈t - c⌉ = ⌊(r : ℝ) - c⌋ + 1 := by
    intro t hrt hts c hc
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast
      have := Int.floor_le ((r : ℝ) - c)
      linarith
    · push_cast
      rw [hs₀] at hts
      linarith
  have hexp : ∀ (t : ℝ≥0), r < t → t ≤ s₀ → ∀ k l,
      depthExponent y t k l = depthExponent y s₀ k l := by
    intro t hrt hts k l
    unfold depthExponent
    rw [hceil t (NNReal.coe_lt_coe.2 hrt) (NNReal.coe_le_coe.2 hts) _ (hδg k l),
      hceil s₀ (NNReal.coe_lt_coe.2 hrs₀) le_rfl _ (hδg k l)]
  have hpos : ∀ t : ℝ≥0, r < t → 0 < (t : ℝ) := fun t ht =>
    lt_of_le_of_lt r.2 (NNReal.coe_lt_coe.2 ht)
  refine ⟨s₀, hrs₀, ?_, ?_, ?_⟩
  · rw [hplus]
    apply le_antisymm
    · refine iSup₂_le fun t ht => ?_
      rw [← Subgroup.map_le_map_iff_of_injective hφ, hH t (hpos t ht), hH s₀ (hpos s₀ hrs₀)]
      intro g hg
      by_cases hts : t ≤ s₀
      · change (g : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y s₀
        have hL : depthLattice F y t = depthLattice F y s₀ := by
          ext X
          simp only [mem_depthLattice, hexp t ht hts]
        rw [← hL]
        exact hg
      · exact depthGroup_antitone y (hpos s₀ hrs₀) (hpos t ht)
          (NNReal.coe_le_coe.2 (le_of_not_ge hts)) hg
    · exact le_iSup₂_of_le s₀ hrs₀ le_rfl
  · have h := hceil s₀ (NNReal.coe_lt_coe.2 hrs₀) le_rfl 0 (by simpa using hδ0)
    simpa using h
  · ext ψ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hψ, hle, hlt⟩
      refine ⟨hψ, ?_⟩
      by_contra hne
      have hgt : (r : ℝ) < val ψ := lt_of_le_of_ne hle (Ne.symm hne)
      obtain ⟨k, l, -, m, hm⟩ := hval ψ hψ
      have hfl := Int.floor_le ((r : ℝ) - (y k - y l))
      have h1 : ⌊(r : ℝ) - (y k - y l)⌋ < m := by
        rw [← Int.cast_lt (R := ℝ)]
        linarith
      have h2 : ((⌊(r : ℝ) - (y k - y l)⌋ + 1 : ℤ) : ℝ) ≤ m := by
        exact_mod_cast h1
      have h3 := hδg k l
      rw [hs₀] at hlt
      push_cast at h2
      simp only [g] at h3
      linarith
    · rintro ⟨hψ, heq⟩
      refine ⟨hψ, heq.ge, ?_⟩
      rw [heq]
      exact NNReal.coe_lt_coe.2 hrs₀

/-- `#{l | l ≠ k} = N - 1`, summed over `k`. -/
theorem sum_sum_ite_eq_zero_one :
    (∑ k : Fin N, ∑ l : Fin N, if k = l then 0 else 1) = N * (N - 1) := by
  have h : ∀ k : Fin N, (∑ l : Fin N, if k = l then 0 else 1) = N - 1 := by
    intro k
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have hf : (Finset.univ.filter fun l : Fin N => ¬k = l) = Finset.univ.erase k := by
      ext l
      simp [eq_comm]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **The five cardinality statements in the abstract setting.** Let `φ : G → GL_N(F)` be an
injective homomorphism with `φ(H_r) = M_r` for `r > 0` and `H_{r+} = ⨆_{s > r} H_s`. Let the
values `val ψ` (`ψ ∈ Ψ`) be the numbers `y_k - y_l + m` with `k ≠ l` and `m ∈ ℤ`, with the
interval counts `hcount`.

* For `0 < r ≤ s`, `|H_r/H_s| = q^(N (⌈s⌉₊ - ⌈r⌉₊) + #{ψ ∈ Ψ | r ≤ val ψ < s})`.
* At positive integral `n`, `|H_n/H_{n+}| = q^(N + #{ψ ∈ Ψ | val ψ = n})`.
* At positive non-integral `r`, `|H_r/H_{r+}| = q^#{ψ ∈ Ψ | val ψ = r}`.
* If all `y_k - y_l` are integers, the positive integral and non-integral graded quotients
  have `q^(N²)` and `1` elements, respectively.
* If no value vanishes, `|H_n/H_{n+}| = q^N` for positive integral `n`. -/
theorem positiveDepth_card_assembly (φ : G →* GL (Fin N) F) (hφ : Function.Injective φ)
    (H Hplus : ℝ≥0 → Subgroup G) (hplus : ∀ r, Hplus r = ⨆ (s : ℝ≥0) (_ : r < s), H s)
    (y : Fin N → ℝ) (hH : ∀ (r : ℝ≥0) (hr : 0 < (r : ℝ)), (H r).map φ = depthGroup y hr)
    (Ψ : Set α) (val : α → ℝ)
    (hval : ∀ ψ ∈ Ψ, ∃ k l, k ≠ l ∧ ∃ m : ℤ, val ψ = y k - y l + m)
    (hex : ∀ k l, k ≠ l → ∀ m : ℤ, ∃ ψ ∈ Ψ, val ψ = y k - y l + m)
    (hcount : ∀ r s : ℝ, r ≤ s → {ψ | ψ ∈ Ψ ∧ r ≤ val ψ ∧ val ψ < s}.ncard =
        ∑ k, ∑ l, if k = l then 0 else (⌈s - (y k - y l)⌉ - ⌈r - (y k - y l)⌉).toNat) :
    (∀ r s : ℝ≥0, 0 < r → r ≤ s →
      Nat.card (H r ⧸ (H s).subgroupOf (H r)) =
        Nat.card 𝓀[F] ^ (N * (⌈(s : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) +
          {ψ | ψ ∈ Ψ ∧ (r : ℝ) ≤ val ψ ∧ val ψ < s}.ncard)) ∧
    (∀ n : ℕ, 0 < n →
      Nat.card (H n ⧸ (Hplus n).subgroupOf (H n)) =
        Nat.card 𝓀[F] ^ (N + {ψ | ψ ∈ Ψ ∧ val ψ = n}.ncard)) ∧
    (∀ r : ℝ≥0, 0 < r → (r : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) →
      Nat.card (H r ⧸ (Hplus r).subgroupOf (H r)) =
        Nat.card 𝓀[F] ^ {ψ | ψ ∈ Ψ ∧ val ψ = r}.ncard) ∧
    ((∀ k l, k ≠ l → ∃ n : ℤ, y k - y l = n) →
      (∀ n : ℕ, 0 < n →
        Nat.card (H n ⧸ (Hplus n).subgroupOf (H n)) = Nat.card 𝓀[F] ^ (N ^ 2)) ∧
      ∀ r : ℝ≥0, 0 < r → (r : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) →
        Nat.card (H r ⧸ (Hplus r).subgroupOf (H r)) = 1) ∧
    ((∀ ψ ∈ Ψ, val ψ ≠ 0) → ∀ n : ℕ, 0 < n →
      Nat.card (H n ⧸ (Hplus n).subgroupOf (H n)) = Nat.card 𝓀[F] ^ N) := by
  have h1 : ∀ r s : ℝ≥0, 0 < r → r ≤ s →
      Nat.card (H r ⧸ (H s).subgroupOf (H r)) =
        Nat.card 𝓀[F] ^ (N * (⌈(s : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) +
          {ψ | ψ ∈ Ψ ∧ (r : ℝ) ≤ val ψ ∧ val ψ < s}.ncard) := by
    intro r s hr hrs
    rw [card_quotient_eq_of_depthGroup φ hφ H y hH hr hrs,
      sum_depthExponent_sub y (NNReal.coe_nonneg r) (NNReal.coe_le_coe.2 hrs),
      hcount _ _ (NNReal.coe_le_coe.2 hrs)]
  -- the graded quotient through `s₀`
  have hg : ∀ r : ℝ≥0, 0 < r → ∃ s₀ : ℝ≥0, ⌈(s₀ : ℝ)⌉ = ⌊(r : ℝ)⌋ + 1 ∧
      Nat.card (H r ⧸ (Hplus r).subgroupOf (H r)) =
        Nat.card 𝓀[F] ^ (N * (⌈(s₀ : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) +
          {ψ | ψ ∈ Ψ ∧ val ψ = r}.ncard) := by
    intro r hr
    obtain ⟨s₀, hrs₀, hplus₀, hceil₀, hset⟩ := exists_plus_eq φ hφ H Hplus hplus y hH Ψ val hval r
    refine ⟨s₀, hceil₀, ?_⟩
    rw [hplus₀, h1 r s₀ hr hrs₀.le, hset]
  have h2 : ∀ n : ℕ, 0 < n →
      Nat.card (H n ⧸ (Hplus n).subgroupOf (H n)) =
        Nat.card 𝓀[F] ^ (N + {ψ | ψ ∈ Ψ ∧ val ψ = n}.ncard) := by
    intro n hn
    obtain ⟨s₀, hceil₀, hcard⟩ := hg n (by exact_mod_cast hn)
    rw [hcard]
    simp only [NNReal.coe_natCast, Nat.ceil_natCast] at hceil₀ ⊢
    rw [Int.floor_natCast] at hceil₀
    have hs₀ : ⌈(s₀ : ℝ)⌉₊ = n + 1 := by
      rw [← Int.ceil_toNat, hceil₀]
      omega
    rw [hs₀, Nat.add_sub_cancel_left, mul_one]
  have hnotint : ∀ r : ℝ≥0, (r : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) → ∀ n : ℤ, (r : ℝ) ≠ n := by
    intro r hr n hn
    apply hr
    have h0 : (0 : ℝ) ≤ n := hn ▸ r.2
    refine ⟨n.toNat, ?_⟩
    rw [hn]
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)
  have h3 : ∀ r : ℝ≥0, 0 < r → (r : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) →
      Nat.card (H r ⧸ (Hplus r).subgroupOf (H r)) =
        Nat.card 𝓀[F] ^ {ψ | ψ ∈ Ψ ∧ val ψ = r}.ncard := by
    intro r hr hrn
    obtain ⟨s₀, hceil₀, hcard⟩ := hg r hr
    rw [hcard]
    have hfl : (⌊(r : ℝ)⌋ : ℝ) < r :=
      lt_of_le_of_ne (Int.floor_le _) (fun h => hnotint r hrn _ h.symm)
    have hcr : ⌈(r : ℝ)⌉ = ⌊(r : ℝ)⌋ + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · linarith
      · linarith [Int.lt_floor_add_one (r : ℝ)]
    have : ⌈(s₀ : ℝ)⌉₊ = ⌈(r : ℝ)⌉₊ := by
      rw [← Int.ceil_toNat, ← Int.ceil_toNat, hceil₀, hcr]
    rw [this, Nat.sub_self, mul_zero, zero_add]
  refine ⟨h1, h2, h3, fun hint => ⟨fun n hn => ?_, fun r hr hrn => ?_⟩, fun hch n hn => ?_⟩
  · -- special point, integral depth
    rw [h2 n hn]
    have hvalint : ∀ ψ ∈ Ψ, ∃ z : ℤ, val ψ = z := by
      intro ψ hψ
      obtain ⟨k, l, hkl, m, hm⟩ := hval ψ hψ
      obtain ⟨z, hz⟩ := hint k l hkl
      exact ⟨z + m, by rw [hm, hz]; push_cast; ring⟩
    have hset : {ψ | ψ ∈ Ψ ∧ val ψ = n} =
        {ψ | ψ ∈ Ψ ∧ (n : ℝ) ≤ val ψ ∧ val ψ < (n : ℝ) + 1 / 2} := by
      ext ψ
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hψ, h⟩
        exact ⟨hψ, h.ge, by rw [h]; linarith⟩
      · rintro ⟨hψ, hle, hlt⟩
        refine ⟨hψ, ?_⟩
        obtain ⟨z, hz⟩ := hvalint ψ hψ
        rw [hz] at hle hlt ⊢
        have h1' : (n : ℤ) ≤ z := by exact_mod_cast hle
        have h2' : z < (n : ℤ) + 1 := by
          have : (z : ℝ) < ((n : ℤ) + 1 : ℤ) := by push_cast; linarith
          exact_mod_cast this
        have : z = n := by omega
        rw [this]
        rfl
    rw [hset, hcount _ _ (by linarith)]
    have hterm : ∀ k l : Fin N, (if k = l then 0 else
        (⌈(n : ℝ) + 1 / 2 - (y k - y l)⌉ - ⌈(n : ℝ) - (y k - y l)⌉).toNat) =
          if k = l then 0 else 1 := by
      intro k l
      split_ifs with hkl
      · rfl
      · obtain ⟨z, hz⟩ := hint k l hkl
        rw [hz]
        have e1 : ⌈(n : ℝ) - z⌉ = (n : ℤ) - z := by
          rw [show (n : ℝ) - z = (((n : ℤ) - z : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
        have e2 : ⌈(n : ℝ) + 1 / 2 - z⌉ = (n : ℤ) - z + 1 := by
          rw [Int.ceil_eq_iff]
          push_cast
          constructor <;> linarith
        rw [e1, e2]
        omega
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hterm k l,
      sum_sum_ite_eq_zero_one]
    congr 1
    rcases N with _ | N
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  · -- special point, non-integral depth
    rw [h3 r hr hrn]
    have hempty : {ψ | ψ ∈ Ψ ∧ val ψ = r} = ∅ := by
      ext ψ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hψ h
      obtain ⟨k, l, hkl, m, hm⟩ := hval ψ hψ
      obtain ⟨z, hz⟩ := hint k l hkl
      exact hnotint r hrn (z + m) (by rw [← h, hm, hz]; push_cast; ring)
    rw [hempty, Set.ncard_empty, pow_zero]
  · -- chamber point
    rw [h2 n hn]
    have hempty : {ψ | ψ ∈ Ψ ∧ val ψ = n} = ∅ := by
      ext ψ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hψ h
      obtain ⟨k, l, hkl, m, hm⟩ := hval ψ hψ
      obtain ⟨ψ', hψ', hv⟩ := hex k l hkl (m - n)
      apply hch ψ' hψ'
      rw [hv]
      push_cast
      linarith
    rw [hempty, Set.ncard_empty, add_zero]

end Langlands.Geometry.Building.GeneralLinearPositiveDepth
