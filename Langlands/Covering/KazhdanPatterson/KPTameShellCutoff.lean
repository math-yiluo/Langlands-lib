import Langlands.Covering.KazhdanPatterson.KPTameShellSums

/-! # Cutting off shell integrals by the inverse in a compact open subgroup -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology

namespace Langlands.KazhdanPatterson

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem exists_ord_eq_of_ne_zero {t : F} (ht : t ≠ 0) :
    ∃ m : ℤ, FML.ord F t = ((m : ℤ) : WithTop ℤ) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr ht)
  exact ⟨m, hm.symm⟩

theorem lattice_subset_lattice {i j : ℤ} (hij : i ≤ j) :
    (FML.lattice F j : Set F) ⊆ FML.lattice F i := by
  intro x hx
  rw [SetLike.mem_coe, FML.mem_lattice] at hx ⊢
  exact le_trans (WithTop.coe_le_coe.mpr hij) hx

/-- A compact subset of `F` lies in a lattice `FML.lattice F (-N)`. -/
theorem exists_subset_lattice_of_isCompact {K : Set F} (hK : IsCompact K) :
    ∃ N : ℤ, K ⊆ FML.lattice F (-N) := by
  have hcov : K ⊆ ⋃ N : ℕ, (FML.lattice F (-(N : ℤ)) : Set F) := by
    intro x _
    rw [Set.mem_iUnion]
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx]; exact zero_mem _⟩
    · obtain ⟨m, hm⟩ := exists_ord_eq_of_ne_zero hx
      refine ⟨m.natAbs, ?_⟩
      rw [SetLike.mem_coe, FML.mem_lattice, hm, WithTop.coe_le_coe]
      omega
  have hdir : Directed (· ⊆ ·) fun N : ℕ => (FML.lattice F (-(N : ℤ)) : Set F) := by
    refine Monotone.directed_le ?_
    intro N N' hNN'
    exact lattice_subset_lattice (by omega)
  obtain ⟨N, hN⟩ := hK.elim_directed_cover _ (fun N => isOpen_lattice _) hcov hdir
  exact ⟨N, hN⟩

/-- A function invariant under multiplication by `1 + x`, `x` of order at least `m`, on the shell
of order `k` is continuous on that shell. -/
theorem continuousOn_ordShell_of_mul_invariant {E : Type*} [TopologicalSpace E] {m k : ℤ}
    (g : F → E) (hg : ∀ x ∈ FML.lattice F m, ∀ t ∈ ordShell k, g ((1 + x) * t) = g t) :
    ContinuousOn g (ordShell k) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : t ≠ 0 := ne_zero_of_mem_ordShell ht
  have hL : (FML.lattice F (m + k) : Set F) ∈ 𝓝 (0 : F) :=
    (isOpen_lattice _).mem_nhds (zero_mem _)
  have hT : Tendsto (fun t' : F => t' - t) (𝓝 t) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr tendsto_id
  have hev : ∀ᶠ t' in 𝓝 t, g t = g t' := by
    filter_upwards [hT hL] with t' ht'
    have hx : (t' - t) * t⁻¹ ∈ FML.lattice F m := by
      have h1 := le_ord_mul (i := m + k) (j := -k) ((FML.mem_lattice F).mp ht')
        (ord_inv_of_eq ht).ge
      rw [FML.mem_lattice]
      simpa using h1
    have h2 : (1 + (t' - t) * t⁻¹) * t = t' := by
      field_simp
      ring
    rw [← hg _ hx t ht, h2]
  exact (continuousAt_const (y := g t)).congr hev

/-- The cutoff region of an additive subgroup `S`: the nonzero `t` with `t⁻¹ ∈ S`. -/
def invCutoff (S : AddSubgroup F) : Set F := {t : F | t ≠ 0 ∧ t⁻¹ ∈ S}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_invCutoff {S : AddSubgroup F} {t : F} : t ∈ invCutoff S ↔ t ≠ 0 ∧ t⁻¹ ∈ S :=
  Iff.rfl

/-- For an additive subgroup `S` containing the lattice of order `-1`, the set of nonzero `t`
with `t⁻¹ ∈ S` is invariant under multiplication by `1 + x`, `x` of order at least `k - 1`, on
the shell of order `k`. -/
theorem mul_one_add_mem_inv_iff (S : AddSubgroup F) (hS : (FML.lattice F (-1) : Set F) ⊆ S)
    {k : ℤ} (hk : 2 ≤ k) {x : F} (hx : x ∈ FML.lattice F (k - 1)) {t : F} (ht : t ∈ ordShell k) :
    ((1 + x) * t)⁻¹ ∈ S ↔ t⁻¹ ∈ S := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ordShell ht
  have hx0 : 0 < FML.ord F x := by
    rw [FML.mem_lattice] at hx
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < k - 1)) hx
  have h1x : FML.ord F (1 + x) = ((0 : ℤ) : WithTop ℤ) := ord_one_add_eq_zero hx0
  have h1x0 : 1 + x ≠ 0 := by
    intro h
    rw [h, FML.ord_zero] at h1x
    exact WithTop.top_ne_coe h1x
  have hd : ((1 + x) * t)⁻¹ = t⁻¹ + t⁻¹ * ((1 + x)⁻¹ * -x) := by
    field_simp
    ring
  have hdm : t⁻¹ * ((1 + x)⁻¹ * -x) ∈ FML.lattice F (-1) := by
    have hnx : -x ∈ FML.lattice F (k - 1) := neg_mem hx
    have h2 := le_ord_mul (i := -k) (j := 0 + (k - 1)) (ord_inv_of_eq ht).ge
      (le_ord_mul (ord_inv_of_eq h1x).ge ((FML.mem_lattice F).mp hnx))
    rw [FML.mem_lattice]
    have h3 : -k + (0 + (k - 1)) = -1 := by ring
    rw [h3] at h2
    exact h2
  rw [hd]
  exact S.add_mem_cancel_right (hS hdm)

section Cutoff

variable [MeasurableSpace F] [BorelSpace F]

/-- **Cutoff of a shell integral.** Let `ψ` be a continuous additive character trivial on the
valuation ring and nontrivial on some element of order at least `-1`, let `S` be an additive
subgroup of `F` containing the lattice of order `-1` and contained in some lattice, and let `g`
be invariant under multiplication by principal units on `F ˣ`. If `ψ(t⁻¹) g(t)` is integrable on
the elements of order at most `1`, then its integral over the nonzero `t` with `t⁻¹ ∈ S` equals
its integral over the elements of order at most `1`. -/
theorem integral_indicator_inv_mem_eq_setIntegral_ordAtMost_one (μF : Measure F)
    [μF.IsAddHaarMeasure] (ψ : AddChar F ℂ) (hψc : Continuous ψ)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ y ≠ 1)
    (S : AddSubgroup F) (hS : (FML.lattice F (-1) : Set F) ⊆ S) {N : ℤ}
    (hSN : (S : Set F) ⊆ FML.lattice F (-N)) (g : F → ℂ)
    (hg : ∀ x ∈ FML.lattice F 1, ∀ t : F, t ≠ 0 → g ((1 + x) * t) = g t)
    (hint : IntegrableOn (fun t => ψ t⁻¹ * g t) (ordAtMost 1) μF) :
    ∫ t, (invCutoff S).indicator (fun t => ψ t⁻¹ * g t) t ∂μF =
      ∫ t in ordAtMost 1, ψ t⁻¹ * g t ∂μF := by
  set R : Set F := invCutoff S with hR
  set h : F → ℂ := fun t => ψ t⁻¹ * g t with hh
  have hSo : IsOpen (S : Set F) :=
    AddSubgroup.isOpen_of_mem_nhds S
      (Filter.mem_of_superset ((isOpen_lattice (-1)).mem_nhds (zero_mem _)) hS)
  have hRm : MeasurableSet R :=
    (measurableSet_singleton (0 : F)).compl.inter (measurable_inv hSo.measurableSet)
  have hsub1 : (ordAtMost 1 : Set F) ⊆ R := by
    intro t ht
    have ht' : FML.ord F t ≤ ((1 : ℤ) : WithTop ℤ) := ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [FML.ord_zero] at ht'
      exact WithTop.top_ne_coe (le_antisymm ht' le_top)
    obtain ⟨m, hm⟩ := exists_ord_eq_of_ne_zero ht0
    refine mem_invCutoff.mpr ⟨ht0, hS ?_⟩
    rw [SetLike.mem_coe, FML.mem_lattice, ord_inv_of_eq hm, WithTop.coe_le_coe]
    rw [hm, WithTop.coe_le_coe] at ht'
    omega
  have hsubN : R ⊆ ordAtMost (1 + (N - 1).toNat) := by
    intro t htR
    obtain ⟨ht0, htS⟩ := mem_invCutoff.mp htR
    obtain ⟨m, hm⟩ := exists_ord_eq_of_ne_zero ht0
    have h1 := hSN htS
    rw [SetLike.mem_coe, FML.mem_lattice, ord_inv_of_eq hm, WithTop.coe_le_coe] at h1
    change FML.ord F t ≤ _
    rw [hm, WithTop.coe_le_coe]
    omega
  -- deep shells contribute nothing
  have hdeep : ∀ k : ℤ, 2 ≤ k →
      IntegrableOn (R.indicator h) (ordShell k) μF ∧
        ∫ t in ordShell k, R.indicator h t ∂μF = 0 := by
    intro k hk
    have hinv : ∀ x ∈ FML.lattice F (k - 1), ∀ t ∈ ordShell k,
        R.indicator g ((1 + x) * t) = R.indicator g t := by
      intro x hx t ht
      have ht0 : t ≠ 0 := ne_zero_of_mem_ordShell ht
      have hx1 : x ∈ FML.lattice F 1 := lattice_subset_lattice (by omega) hx
      have hx0 : 0 < FML.ord F x := by
        rw [FML.mem_lattice] at hx1
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr one_pos) hx1
      have hxt0 : (1 + x) * t ≠ 0 := by
        intro h0
        have := ord_mul_one_add (t := t) hx0
        rw [h0, FML.ord_zero] at this
        exact (FML.ord_ne_top_iff F).mpr ht0 this.symm
      have hmem : (1 + x) * t ∈ R ↔ t ∈ R := by
        simp only [hR, mem_invCutoff, ne_eq, hxt0, ht0, not_false_eq_true, true_and]
        exact mul_one_add_mem_inv_iff S hS hk hx ht
      by_cases htR : t ∈ R
      · rw [Set.indicator_of_mem htR, Set.indicator_of_mem (hmem.mpr htR), hg x hx1 t ht0]
      · rw [Set.indicator_of_notMem htR, Set.indicator_of_notMem (fun h' => htR (hmem.mp h'))]
    have hcont : ContinuousOn (R.indicator g) (ordShell k) :=
      continuousOn_ordShell_of_mul_invariant _ hinv
    have heq : R.indicator h = fun t => ψ t⁻¹ * R.indicator g t := by
      funext t
      exact Set.indicator_mul_right R (fun t => ψ t⁻¹) g
    have hψinv : ContinuousOn (fun t : F => ψ t⁻¹) (ordShell k) :=
      hψc.comp_continuousOn
        (continuousOn_inv₀.mono fun t ht => ne_zero_of_mem_ordShell ht)
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact (hψinv.mul hcont).integrableOn_compact (isCompact_ordShell k)
    · rw [heq]
      exact setIntegral_ordShell_addChar_inv_eq_zero μF ψ hψc hψ0 hy hψy hk _ hcont hinv
  -- induction over the shells of order `2, …, 1 + M`
  have hind : ∀ M : ℕ, IntegrableOn (R.indicator h) (ordAtMost (1 + (M : ℤ))) μF ∧
      ∫ t in ordAtMost (1 + (M : ℤ)), R.indicator h t ∂μF = ∫ t in ordAtMost 1, h t ∂μF := by
    intro M
    induction M with
    | zero =>
      have hEq : Set.EqOn h (R.indicator h) (ordAtMost 1) := fun t ht =>
        (Set.indicator_of_mem (hsub1 ht) h).symm
      simp only [Nat.cast_zero, add_zero]
      exact ⟨hint.congr_fun hEq (measurableSet_ordAtMost 1),
        (setIntegral_congr_fun (measurableSet_ordAtMost 1) hEq).symm⟩
    | succ M ih =>
      have hset : (ordAtMost (1 + ((M + 1 : ℕ) : ℤ)) : Set F) =
          ordAtMost (1 + (M : ℤ)) ∪ ordShell (2 + (M : ℤ)) := by
        ext t
        change FML.ord F t ≤ _ ↔ FML.ord F t ≤ _ ∨ FML.ord F t = _
        generalize FML.ord F t = o
        induction o using WithTop.recTopCoe with
        | top => simp only [top_le_iff, WithTop.coe_ne_top, WithTop.top_ne_coe, or_self]
        | coe m =>
          simp only [WithTop.coe_le_coe, WithTop.coe_inj]
          push_cast
          omega
      have hdisj : Disjoint (ordAtMost (1 + (M : ℤ)) : Set F) (ordShell (2 + (M : ℤ))) := by
        rw [Set.disjoint_left]
        intro t h1 h2
        have h1' : FML.ord F t ≤ _ := h1
        have h2' : FML.ord F t = _ := h2
        rw [h2', WithTop.coe_le_coe] at h1'
        omega
      obtain ⟨hdi, hdz⟩ := hdeep (2 + (M : ℤ)) (by omega)
      rw [hset]
      refine ⟨ih.1.union hdi, ?_⟩
      rw [setIntegral_union hdisj (measurableSet_ordShell _) ih.1 hdi, hdz, add_zero, ih.2]
  obtain ⟨_, hfin⟩ := hind (N - 1).toNat
  rw [← hfin, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  exact Set.indicator_of_notMem (fun h' => ht (hsubN h')) h

/-- If `g` is invariant under multiplication by principal units on `F ˣ`, then `ψ(t⁻¹) g(t)` is
integrable on every shell. -/
theorem integrableOn_ordShell_of_mul_invariant (μF : Measure F) [μF.IsAddHaarMeasure]
    (ψ : AddChar F ℂ) (hψc : Continuous ψ) (g : F → ℂ)
    (hg : ∀ x ∈ FML.lattice F 1, ∀ t : F, t ≠ 0 → g ((1 + x) * t) = g t) (k : ℤ) :
    IntegrableOn (fun t => ψ t⁻¹ * g t) (ordShell k) μF := by
  have hcont : ContinuousOn g (ordShell k) :=
    continuousOn_ordShell_of_mul_invariant (m := 1) g fun x hx t ht =>
      hg x hx t (ne_zero_of_mem_ordShell ht)
  have hψinv : ContinuousOn (fun t : F => ψ t⁻¹) (ordShell k) :=
    hψc.comp_continuousOn (continuousOn_inv₀.mono fun t ht => ne_zero_of_mem_ordShell ht)
  exact (hψinv.mul hcont).integrableOn_compact (isCompact_ordShell k)

/-- **Cutoff integral as a geometric series.** In the situation of
`integral_indicator_inv_mem_eq_setIntegral_ordAtMost_one`, suppose moreover that
`g(a t) = ρ |a|⁻¹ g(t)` on the shells of nonpositive order, where `a` has order `-n < 0` and
`‖ρ‖ < 1`. Then the cutoff integral is the integral over the shell of order `1` plus
`(1 - ρ)⁻¹` times the sum of the integrals over the shells of order `0, -1, …, -(n - 1)`. -/
theorem integral_indicator_inv_mem_eq_add_geometric (μF : Measure F)
    [μF.IsAddHaarMeasure] (ψ : AddChar F ℂ) (hψc : Continuous ψ)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ y ≠ 1)
    (S : AddSubgroup F) (hS : (FML.lattice F (-1) : Set F) ⊆ S) {N : ℤ}
    (hSN : (S : Set F) ⊆ FML.lattice F (-N)) (g : F → ℂ)
    (hg : ∀ x ∈ FML.lattice F 1, ∀ t : F, t ≠ 0 → g ((1 + x) * t) = g t)
    {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) (hae : FML.ord F a = ((-(n : ℤ) : ℤ) : WithTop ℤ))
    {ρ : ℂ} (hρ : ‖ρ‖ < 1)
    (hga : ∀ k ≤ 0, ∀ t ∈ ordShell k,
      g (a * t) = ρ * ((BaseChange.residueAbsoluteNNReal F a : ℝ) : ℂ)⁻¹ * g t) :
    ∫ t, (invCutoff S).indicator (fun t => ψ t⁻¹ * g t) t ∂μF =
      ∫ t in ordShell 1, ψ t⁻¹ * g t ∂μF +
        (1 - ρ)⁻¹ * ∑ j : Fin n, ∫ t in ordShell (-((j : ℕ) : ℤ)), ψ t⁻¹ * g t ∂μF := by
  have hψS : ∀ k ≤ 0, ∀ t ∈ ordShell k, ψ t⁻¹ = 1 := fun k hk t ht => by
    apply hψ0
    rw [FML.mem_lattice, ord_inv_of_eq ht]
    exact WithTop.coe_le_coe.mpr (by omega)
  have hf : ∀ k ≤ 0, ∀ t ∈ ordShell k, ψ (a * t)⁻¹ * g (a * t) =
      ρ * ((BaseChange.residueAbsoluteNNReal F a : ℝ) : ℂ)⁻¹ * (ψ t⁻¹ * g t) := by
    intro k hk t ht
    have hat : a * t ∈ ordShell (-(n : ℤ) + k) := (mul_mem_ordShell_iff hae k t).mpr ht
    rw [hψS _ (by omega) _ hat, hψS k hk t ht, hga k hk t ht, one_mul, one_mul]
  obtain ⟨hint, heq⟩ := integrableOn_ordAtMost_one_and_setIntegral_eq μF ha hae
    (fun t => ψ t⁻¹ * g t) hn hρ (integrableOn_ordShell_of_mul_invariant μF ψ hψc g hg) hf
  rw [integral_indicator_inv_mem_eq_setIntegral_ordAtMost_one μF ψ hψc hψ0 hy hψy S hS hSN g hg
    hint, heq]

end Cutoff

end Langlands.KazhdanPatterson
