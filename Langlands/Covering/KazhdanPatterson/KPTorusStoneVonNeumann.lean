import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction
import Mathlib.GroupTheory.Commutator.Basic

/-!
# An abstract Stone–von Neumann comparison for induced representations of a torus cover

Let `T` be a subgroup of a topological group `E` whose commutators lie in a finite central
subgroup `Z`, and let `S` and `H` be two maximal commutative subgroups of `T`. This module
compares the representations of `T` by right translation on the functions induced from a
character `χ₀` of `S` and from a character `χ'` of `H` agreeing with `χ₀` on `S ∩ H`
(`kpTorusInducedFunctions`), under the hypotheses collected in
`IsKPTorusStoneVonNeumannDatum`. The hypotheses abstract the situation of Kazhdan and Patterson
(1984, §0.3 and pp. 107–109), where `T` is the preimage `H̃_𝔸` of the adelic diagonal torus in
their cover of `GL_r(𝔸_K)`, `S = H*_k H̃_{n,𝔸} Z̃_𝔸` and `H = H̃_{*,𝔸}`; this module does not
verify them for that cover.

The main result is `IsKPTorusStoneVonNeumannDatum.stoneVonNeumann`: when `H / (S ∩ H)` is
compact, for every `H`-invariant probability measure on it the average `kpTorusAverage` is a
linear isomorphism, commuting with right translations by `T`, from the functions induced from
`χ₀` onto those induced from `χ'`, and both representations are irreducible.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Topology Langlands.Global Langlands.Covering.GenuineAutomorphic
open scoped commutatorElement Pointwise

universe u v

section Commutators

variable {G : Type*} [Group G]

/-- `a b = ⁅a, b⁆ b a`. -/
theorem mul_eq_commutatorElement_mul (a b : G) : a * b = ⁅a, b⁆ * (b * a) := by
  rw [commutatorElement_def]; group

/-- If `⁅b, c⁆` commutes with `a`, then `⁅a b, c⁆ = ⁅b, c⁆ ⁅a, c⁆`. -/
theorem commutatorElement_mul_left_of_commute {a b c : G} (h : ⁅b, c⁆ * a = a * ⁅b, c⁆) :
    ⁅a * b, c⁆ = ⁅b, c⁆ * ⁅a, c⁆ := by
  calc ⁅a * b, c⁆ = a * ⁅b, c⁆ * c * a⁻¹ * c⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = ⁅b, c⁆ * a * c * a⁻¹ * c⁻¹ := by rw [← h]
    _ = ⁅b, c⁆ * ⁅a, c⁆ := by simp only [commutatorElement_def]; group

/-- If `⁅a, c⁆` commutes with `b`, then `⁅a, b c⁆ = ⁅a, b⁆ ⁅a, c⁆`. -/
theorem commutatorElement_mul_right_of_commute {a b c : G} (h : ⁅a, c⁆ * b = b * ⁅a, c⁆) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  calc ⁅a, b * c⁆ = a * b * a⁻¹ * (b⁻¹ * (b * ⁅a, c⁆) * b⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = a * b * a⁻¹ * (b⁻¹ * (⁅a, c⁆ * b) * b⁻¹) := by rw [h]
    _ = ⁅a, b⁆ * ⁅a, c⁆ := by simp only [commutatorElement_def]; group

/-- If `⁅b, c⁆` commutes with `b`, then `⁅b⁻¹, c⁆ = ⁅b, c⁆⁻¹`. -/
theorem commutatorElement_inv_left_of_commute {b c : G} (h : ⁅b, c⁆ * b⁻¹ = b⁻¹ * ⁅b, c⁆) :
    ⁅b⁻¹, c⁆ = ⁅b, c⁆⁻¹ := by
  have h1 := commutatorElement_mul_left_of_commute (a := b⁻¹) (b := b) (c := c) h
  rw [inv_mul_cancel, commutatorElement_one_left] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm).trans rfl

end Commutators

/-- No small subgroups in `ℂ`: if all powers of `g` stay within distance `ε < 1` of one, then
`g = 1`. -/
theorem complex_eq_one_of_forall_norm_pow_sub_one_le {g : ℂ} {ε : ℝ} (hε : ε < 1)
    (h : ∀ n : ℕ, ‖g ^ n - 1‖ ≤ ε) : g = 1 := by
  by_contra hg
  have hd : 0 < ‖g - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hg)
  have key (n : ℕ) : (n : ℝ) * ‖g - 1‖ ≤ ε + n * (ε * ‖g - 1‖) := by
    have hid : (n : ℂ) * (g - 1) =
        (g ^ n - 1) - ∑ k ∈ Finset.range n, (g ^ k - 1) * (g - 1) := by
      rw [← geom_sum_mul g n, ← Finset.sum_mul, ← sub_mul, ← Finset.sum_sub_distrib]
      simp
    have h1 : ‖(n : ℂ) * (g - 1)‖ = n * ‖g - 1‖ := by
      rw [norm_mul]
      simp
    calc (n : ℝ) * ‖g - 1‖
        = ‖(g ^ n - 1) - ∑ k ∈ Finset.range n, (g ^ k - 1) * (g - 1)‖ := by
          rw [← hid, h1]
      _ ≤ ‖g ^ n - 1‖ + ‖∑ k ∈ Finset.range n, (g ^ k - 1) * (g - 1)‖ := norm_sub_le _ _
      _ ≤ ε + ∑ k ∈ Finset.range n, ‖(g ^ k - 1) * (g - 1)‖ :=
          add_le_add (h n) (norm_sum_le _ _)
      _ ≤ ε + ∑ _k ∈ Finset.range n, ε * ‖g - 1‖ := by
          gcongr with k hk
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))
      _ = ε + n * (ε * ‖g - 1‖) := by simp
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (h 0)
  obtain ⟨n, hn⟩ := exists_nat_gt (ε / ((1 - ε) * ‖g - 1‖))
  have hpos : 0 < (1 - ε) * ‖g - 1‖ := mul_pos (by linarith) hd
  have h2 := key n
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

section GeneralLemmas

/-- A continuous complex function with finite range is locally constant. -/
theorem isLocallyConstant_of_continuous_of_finite_range {X : Type*} [TopologicalSpace X]
    {g : X → ℂ} (hg : Continuous g) (hR : (Set.range g).Finite) : IsLocallyConstant g := by
  intro A
  have h : g ⁻¹' A = (g ⁻¹' (Set.range g \ A))ᶜ := by
    ext x
    simp
  rw [h]
  exact ((hR.subset Set.sdiff_subset).isClosed.preimage hg).isOpen_compl

/-- A function on a quotient `G ⧸ N` is locally constant if its composite with the quotient map
is. -/
theorem isLocallyConstant_of_comp_mk {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} {Y : Type*} {g : G ⧸ N → Y}
    (hg : IsLocallyConstant (g ∘ (QuotientGroup.mk : G → G ⧸ N))) : IsLocallyConstant g :=
  fun A => (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.mp (hg A)

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem integrable_of_continuous_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℂ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (isClosed_tsupport g).isCompact

/-- On a compact quotient `G ⧸ N`, a probability measure invariant under `G` gives positive
mass to every nonempty open set. -/
theorem measure_ne_zero_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} [CompactSpace (G ⧸ N)] [MeasurableSpace (G ⧸ N)]
    (μ : Measure (G ⧸ N)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ N) μ]
    {U : Set (G ⧸ N)} (hU : IsOpen U) (hne : U.Nonempty) : μ U ≠ 0 := by
  classical
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
  have hcover : (Set.univ : Set (G ⧸ N)) ⊆ ⋃ g : G, g • U := by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine Set.mem_iUnion.mpr ⟨g * g₀⁻¹, Set.mem_smul_set.mpr ⟨_, hq₀, ?_⟩⟩
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : G => g • U)
    (fun g => hU.smul g) hcover
  intro h0
  have h1 : μ Set.univ ≤ ∑ g ∈ t, μ (g • U) :=
    (measure_mono ht).trans (measure_biUnion_finset_le t _)
  simp [measure_smul, h0] at h1

/-- A finite Fourier argument. Let `G` be a locally constant function on a compact space `X` with
a finite measure charging every nonempty open set, and let `M` be a monoid of locally constant
functions `X → ℂ` with values in the `N`-th roots of unity, equal to `1` at `x₀`, such that `G`
takes the value `G x₀` wherever all elements of `M` equal `1`. If `∫ φ G dμ = 0` for all
`φ ∈ M`, then `G x₀ = 0`. -/
theorem eq_zero_of_forall_integral_mul_eq_zero {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (hpos : ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0)
    {G : X → ℂ} (hG : IsLocallyConstant G) (x₀ : X) (M : Submonoid (X → ℂ)) {N : ℕ}
    (hN : 0 < N) (hMlc : ∀ φ ∈ M, IsLocallyConstant φ) (hMpow : ∀ φ ∈ M, ∀ x, φ x ^ N = 1)
    (hMone : ∀ φ ∈ M, φ x₀ = 1) (hMsep : ∀ x, (∀ φ ∈ M, φ x = 1) → G x = G x₀)
    (hMint : ∀ φ ∈ M, ∫ x, φ x * G x ∂μ = 0) : G x₀ = 0 := by
  classical
  have hO : IsOpen {x | G x = G x₀} := hG.isOpen_fiber _
  have hK : IsCompact {x | G x = G x₀}ᶜ := hO.isClosed_compl.isCompact
  have hcover : {x | G x = G x₀}ᶜ ⊆ ⋃ φ : M, {x | (φ : X → ℂ) x ≠ 1} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hcon
    exact hx (hMsep x fun φ hφ => hcon ⟨φ, hφ⟩)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun φ : M => {x | (φ : X → ℂ) x ≠ 1})
    (fun φ => ((hMlc φ φ.2).isClosed_fiber 1).isOpen_compl) hcover
  set Q₃ : Set X := {x | ∀ φ ∈ t, (φ : X → ℂ) x = 1} with hQ₃def
  have hQ₃O : ∀ x ∈ Q₃, G x = G x₀ := by
    intro x hx
    by_contra hxO
    obtain ⟨φ, hφt, hφx⟩ := Set.mem_iUnion₂.mp (ht hxO)
    exact hφx (hx φ hφt)
  have hQ₃open : IsOpen Q₃ := by
    have : Q₃ = ⋂ φ ∈ t, {x | (φ : X → ℂ) x = 1} := by
      ext x
      simp [hQ₃def]
    rw [this]
    exact isOpen_biInter_finset fun φ _ => (hMlc φ φ.2).isOpen_fiber 1
  have hx₀ : x₀ ∈ Q₃ := fun φ _ => hMone φ φ.2
  have hgeom : ∀ φ ∈ M, ∀ x, ∑ m ∈ Finset.range N, (φ x) ^ m =
      if φ x = 1 then (N : ℂ) else 0 := by
    intro φ hφ x
    split_ifs with h
    · simp [h]
    · rw [geom_sum_eq h, hMpow φ hφ x, sub_self, zero_div]
  have hprod : ∀ x, (∏ φ : t, ∑ m ∈ Finset.range N, ((φ : M) : X → ℂ) x ^ m) =
      Q₃.indicator (fun _ => (N : ℂ) ^ Fintype.card t) x := by
    intro x
    by_cases hx : x ∈ Q₃
    · rw [Set.indicator_of_mem hx]
      have : ∀ φ : t, ∑ m ∈ Finset.range N, ((φ : M) : X → ℂ) x ^ m = N := by
        intro φ
        rw [hgeom _ φ.1.2 x, ite_eq_left (hx φ φ.2)]
      simp only [this, Finset.prod_const, Finset.card_univ]
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨φ, hφt, hφx⟩ : ∃ φ ∈ t, (φ : X → ℂ) x ≠ 1 := by
        by_contra hcon
        push Not at hcon
        exact hx hcon
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨φ, hφt⟩)
      rw [hgeom _ φ.2 x, ite_eq_right hφx]
  have hmemM : ∀ e : t → ℕ, (∏ φ : t, ((φ : M) : X → ℂ) ^ e φ) ∈ M :=
    fun e => M.prod_mem fun φ _ => M.pow_mem φ.1.2 _
  have hint : ∫ x, Q₃.indicator (fun _ => (N : ℂ) ^ Fintype.card t * G x₀) x ∂μ = 0 := by
    have h1 : (fun x => Q₃.indicator (fun _ => (N : ℂ) ^ Fintype.card t * G x₀) x) =
        fun x => ∑ e ∈ Fintype.piFinset (fun _ : t => Finset.range N),
          (∏ φ : t, ((φ : M) : X → ℂ) ^ e φ) x * G x := by
      funext x
      rw [← Finset.sum_mul]
      simp only [Finset.prod_apply, Pi.pow_apply]
      rw [← Finset.prod_univ_sum, hprod x]
      by_cases hx : x ∈ Q₃
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hQ₃O x hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    rw [h1, integral_finsetSum]
    · exact Finset.sum_eq_zero fun e _ => hMint _ (hmemM e)
    · intro e _
      exact integrable_of_continuous_of_compactSpace μ
        ((hMlc _ (hmemM e)).continuous.mul hG.continuous)
  rw [integral_indicator_const _ hQ₃open.measurableSet] at hint
  have hreal : μ.real Q₃ ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hpos Q₃ hQ₃open ⟨x₀, hx₀⟩, measure_ne_top μ Q₃⟩
  have h2 := (smul_eq_zero.mp hint).resolve_left hreal
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne'))

/-- A representation linearly isomorphic, compatibly with the actions, to an irreducible
representation is irreducible. -/
theorem isIrreducible_of_linearEquiv {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : V ≃ₗ[ℂ] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) (hσ : σ.IsIrreducible) :
    ρ.IsIrreducible := by
  have key : ∀ U : Subrepresentation ρ, (∀ v ∈ U.toSubmodule, v = 0) ∨
      ∀ v, v ∈ U.toSubmodule := by
    intro U
    let U' : Subrepresentation σ :=
      { toSubmodule := U.toSubmodule.map (e : V →ₗ[ℂ] W)
        apply_mem_toSubmodule := by
          intro g w hw
          obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
          exact Submodule.mem_map.mpr ⟨ρ g v, U.apply_mem_toSubmodule g hv, he g v⟩ }
    rcases hσ.eq_bot_or_eq_top U' with h | h
    · left
      intro v hv
      have hmem : e v ∈ U'.toSubmodule := Submodule.mem_map_of_mem hv
      rw [h] at hmem
      exact e.map_eq_zero_iff.mp ((Submodule.mem_bot ℂ).mp hmem)
    · right
      intro v
      have hmem : e v ∈ U'.toSubmodule := by
        rw [h]
        exact Submodule.mem_top
      obtain ⟨v', hv', hvv⟩ := Submodule.mem_map.mp hmem
      rw [← e.injective hvv]
      exact hv'
  obtain ⟨a, b, hab⟩ := hσ.exists_pair_ne
  have hW : ∃ w : W, w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hab
    apply Subrepresentation.toSubmodule_injective
    ext w
    rw [hcon w]
    exact ⟨fun _ => b.toSubmodule.zero_mem, fun _ => a.toSubmodule.zero_mem⟩
  obtain ⟨w, hw⟩ := hW
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · have hmem : e.symm w ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← h] at hmem
    exact hw (by simpa using congrArg e ((Submodule.mem_bot ℂ).mp hmem))
  · rcases key U with h | h
    · left
      apply Subrepresentation.toSubmodule_injective
      exact (Submodule.eq_bot_iff _).mpr h
    · right
      apply Subrepresentation.toSubmodule_injective
      exact Submodule.eq_top_iff'.mpr h

/-- Let `μ` be a probability measure on `G ⧸ N` invariant under a commutative group `G`. If an
integrable function `g` on `G ⧸ N` is invariant under left translation by a subgroup `G₁` of finite
index, its integral is the average of its values at representatives of `G ⧸ G₁`. In particular it
does not depend on `μ`. -/
theorem integral_eq_sum_of_smul_invariant {G : Type*} [Group G]
    (hcomm : ∀ a b : G, a * b = b * a) {N G₁ : Subgroup G} [Fintype (G ⧸ G₁)]
    [MeasurableSpace (G ⧸ N)] [MeasurableConstSMul G (G ⧸ N)] (μ : Measure (G ⧸ N))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ N) μ] {g : G ⧸ N → ℂ}
    (hg : Integrable g μ)
    (hg₁ : ∀ a ∈ G₁, ∀ b : G, g (QuotientGroup.mk (a * b)) = g (QuotientGroup.mk b)) :
    ∫ q, g q ∂μ = (Fintype.card (G ⧸ G₁) : ℂ)⁻¹ *
      ∑ c : G ⧸ G₁, g (QuotientGroup.mk c.out) := by
  classical
  have hsum : ∀ q : G ⧸ N, ∑ c : G ⧸ G₁, g ((c.out : G) • q) =
      ∑ c : G ⧸ G₁, g (QuotientGroup.mk c.out) := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    have hterm : ∀ c : G ⧸ G₁, g ((c.out : G) • (QuotientGroup.mk b : G ⧸ N)) =
        g (QuotientGroup.mk ((b • c).out)) := by
      intro c
      have h1 : (QuotientGroup.mk (b * c.out) : G ⧸ G₁) =
          QuotientGroup.mk ((b • c).out) := by
        rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
          QuotientGroup.out_eq']
      rw [QuotientGroup.eq] at h1
      have h2 : (b • c).out =
          ((b * c.out)⁻¹ * (b • c).out) * (b * c.out) := by
        rw [hcomm ((b * c.out)⁻¹ * (b • c).out) (b * c.out),
          mul_inv_cancel_left]
      rw [h2, hg₁ _ h1, MulAction.Quotient.smul_mk, smul_eq_mul, hcomm c.out b]
    rw [Finset.sum_congr rfl fun c _ => hterm c]
    exact Equiv.sum_comp (MulAction.toPerm b) fun c : G ⧸ G₁ => g (QuotientGroup.mk c.out)
  have hint : ∀ c : G ⧸ G₁, ∫ q, g ((c.out : G) • q) ∂μ = ∫ q, g q ∂μ :=
    fun c => integral_smul_eq_self g
  have hint2 : ∀ c : G ⧸ G₁, Integrable (fun q => g ((c.out : G) • q)) μ := fun c =>
    ((measurePreserving_smul (c.out : G) μ).integrable_comp_emb
      (MeasurableEquiv.smul (c.out : G)).measurableEmbedding).mpr hg
  have key : (Fintype.card (G ⧸ G₁) : ℂ) * ∫ q, g q ∂μ =
      ∑ c : G ⧸ G₁, g (QuotientGroup.mk c.out) := by
    calc (Fintype.card (G ⧸ G₁) : ℂ) * ∫ q, g q ∂μ
        = ∑ c : G ⧸ G₁, ∫ q, g ((c.out : G) • q) ∂μ := by
          simp only [hint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∫ q, ∑ c : G ⧸ G₁, g ((c.out : G) • q) ∂μ :=
          (integral_finsetSum _ fun c _ => hint2 c).symm
      _ = ∑ c : G ⧸ G₁, g (QuotientGroup.mk c.out) := by
          simp only [hsum, integral_const, probReal_univ, one_smul]
  have hcard : (Fintype.card (G ⧸ G₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← key, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- If `G ⧸ N` is compact and `G₁ ⊇ N` is an open subgroup, then `G ⧸ G₁` is finite. -/
theorem finite_quotient_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N G₁ : Subgroup G} [CompactSpace (G ⧸ N)] (hle : N ≤ G₁)
    (hG₁ : IsOpen (G₁ : Set G)) : Finite (G ⧸ G₁) := by
  have : DiscreteTopology (G ⧸ G₁) := QuotientGroup.discreteTopology hG₁
  have hc : Continuous (Subgroup.quotientMapOfLE hle) := by
    rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
    exact QuotientGroup.continuous_mk
  have hs : Function.Surjective (Subgroup.quotientMapOfLE hle) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have : CompactSpace (G ⧸ G₁) := hs.compactSpace hc
  exact finite_of_compact_of_discrete

end GeneralLemmas

section Abstract

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E]

/-- Right translation on induced functions is right translation of the functions. -/
theorem kpTorusInducedRepresentation_apply [IsTopologicalGroup E] (p : E →* AdelicGL K r)
    (T M : Subgroup E)
    (hM : M ≤ T) (χ : M →* ℂˣ) (y x : T) (f : kpTorusInducedFunctions p T M hM χ) :
    ((kpTorusInducedRepresentation p T M hM χ y f : kpTorusInducedFunctions p T M hM χ) :
      T → ℂ) x = (f : T → ℂ) (x * y) :=
  rfl

/-- The hypotheses of the abstract Stone–von Neumann comparison, for a subgroup `T` of `E`, two
subgroups `S` and `H` of `T`, a subgroup `P` of `S ∩ H` central in `T`, a finite subgroup `Z` of
`S ∩ H` central in `T`, and characters `χ₀` of `S` and `χ'` of `H`:
* `S` and `H` are maximal commutative subgroups of `T`;
* all commutators of elements of `T` lie in `Z`, and `χ'` is injective on `Z`;
* `χ₀` and `χ'` agree on `S ∩ H`, and `χ'` is continuous;
* `H` is open in `T`;
* (small subgroups) every neighbourhood of `1` in `T` contains a subgroup `L` of elements with
  trivial archimedean component such that near `1` every element with trivial archimedean
  component lies in `L` and every element lies in `P L`;
* (finiteness of supports) for every neighbourhood `U` of `1` in `T`, the elements of `T`
  commuting with the elements of `U ∩ H` with trivial archimedean component lie in finitely many
  cosets of `H`. -/
structure IsKPTorusStoneVonNeumannDatum (p : E →* AdelicGL K r) (T S H P Z : Subgroup E)
    (χ₀ : S →* ℂˣ) (χ' : H →* ℂˣ) : Prop where
  S_le : S ≤ T
  H_le : H ≤ T
  H_comm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a
  H_max : ∀ x ∈ T, (∀ h ∈ H, x * h = h * x) → x ∈ H
  S_comm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a
  S_max : ∀ x ∈ T, (∀ s ∈ S, x * s = s * x) → x ∈ S
  Z_le_S : Z ≤ S
  Z_le_H : Z ≤ H
  Z_finite : (Z : Set E).Finite
  Z_central : ∀ z ∈ Z, ∀ x ∈ T, z * x = x * z
  commutator_mem : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ ∈ Z
  P_le_S : P ≤ S
  P_le_H : P ≤ H
  P_central : ∀ a ∈ P, ∀ x ∈ T, a * x = x * a
  agree : ∀ (x : E) (hS : x ∈ S) (hH : x ∈ H), χ₀ ⟨x, hS⟩ = χ' ⟨x, hH⟩
  eq_one_of_mem_Z : ∀ (z : E) (hz : z ∈ Z), χ' ⟨z, Z_le_H hz⟩ = 1 → z = 1
  continuous_χ' : Continuous χ'
  isOpen_H : IsOpen ((H.subgroupOf T : Subgroup T) : Set T)
  small : ∀ U ∈ 𝓝 (1 : T), ∃ L : Subgroup T, (L : Set T) ⊆ U ∧
    (∀ u ∈ L, AdelicGL.infinite K r (p u) = 1) ∧
    ∃ N ∈ 𝓝 (1 : T), ∀ y ∈ N, (AdelicGL.infinite K r (p y) = 1 → y ∈ L) ∧
      ∃ a : T, (a : E) ∈ P ∧ ∃ l ∈ L, y = a * l
  support : ∀ U ∈ 𝓝 (1 : T), ∃ F : Finset T, ∀ x : T,
    (∀ u ∈ U, (u : E) ∈ H → AdelicGL.infinite K r (p u) = 1 → x * u = u * x) →
      ∃ y ∈ F, ((x * y⁻¹ : T) : E) ∈ H

/-- The function on `T` equal to `χ` on a subgroup `H` and to `0` off `H`. -/
def kpTorusDelta {T H : Subgroup E} (χ : H →* ℂˣ) (x : T) : ℂ := by
  classical
  exact if hx : (x : E) ∈ H then (χ ⟨x, hx⟩ : ℂ) else 0

/-- The function on `T` equal to `s m ↦ χ₀(s) χ'(m)` on `S H` (`s ∈ S`, `m ∈ H`) and to `0` off
`S H`. It is well defined when `χ₀` and `χ'` agree on `S ∩ H`
(`IsKPTorusStoneVonNeumannDatum.sh_apply`). -/
def kpTorusSHFunction {T S H : Subgroup E} (χ₀ : S →* ℂˣ) (χ' : H →* ℂˣ) (x : T) : ℂ := by
  classical
  exact if hx : ∃ a : S × H, (x : E) = a.1 * a.2 then
    (χ₀ hx.choose.1 : ℂ) * χ' hx.choose.2 else 0

namespace IsKPTorusStoneVonNeumannDatum

variable {p : E →* AdelicGL K r} {T S H P Z : Subgroup E} {χ₀ : S →* ℂˣ} {χ' : H →* ℂˣ}
  (d : IsKPTorusStoneVonNeumannDatum p T S H P Z χ₀ χ')

include d

/-- `⁅x, y⁆` lies in `H` for `x, y ∈ T`. -/
theorem commutator_mem_H {x y : E} (hx : x ∈ T) (hy : y ∈ T) : ⁅x, y⁆ ∈ H :=
  d.Z_le_H (d.commutator_mem x hx y hy)

/-- `⁅x, y⁆` commutes with every element of `T`. -/
theorem commutator_central {x y : E} (hx : x ∈ T) (hy : y ∈ T) {t : E} (ht : t ∈ T) :
    ⁅x, y⁆ * t = t * ⁅x, y⁆ :=
  d.Z_central _ (d.commutator_mem x hx y hy) t ht

/-- `H` is normal in `T`: `t⁻¹ k t ∈ H` for `k ∈ H` and `t ∈ T`. -/
theorem conj_mem_H {k t : E} (hk : k ∈ H) (ht : t ∈ T) : t⁻¹ * k * t ∈ H := by
  have h1 : t⁻¹ * k * t = ⁅t⁻¹, k⁆ * k := by rw [commutatorElement_def]; group
  rw [h1]
  exact H.mul_mem (d.commutator_mem_H (T.inv_mem ht) (d.H_le hk)) hk

/-- The value of `χ'` on the commutator `⁅x, m⁆` of `x ∈ T` and `m ∈ H`. -/
def beta (x : T) (m : H) : ℂˣ :=
  χ' ⟨⁅(x : E), (m : E)⁆, d.commutator_mem_H x.2 (d.H_le m.2)⟩

theorem beta_one (m : H) : d.beta 1 m = 1 := by
  have : (⟨⁅((1 : T) : E), (m : E)⁆, d.commutator_mem_H (1 : T).2 (d.H_le m.2)⟩ : H) = 1 :=
    Subtype.ext (by simp)
  simp only [beta, this, map_one]

/-- `β(h x, m) = β(x, m)` for `h ∈ H`. -/
theorem beta_mul_left (h : H) (x : T) (m : H) :
    d.beta (⟨h, d.H_le h.2⟩ * x) m = d.beta x m := by
  have hE : ⁅(h : E) * x, (m : E)⁆ = ⁅(x : E), (m : E)⁆ := by
    rw [commutatorElement_mul_left_of_commute (d.commutator_central x.2 (d.H_le m.2)
      (d.H_le h.2)), (commutatorElement_eq_one_iff_mul_comm).mpr (d.H_comm _ h.2 _ m.2), mul_one]
  unfold beta
  congr 1
  exact Subtype.ext hE

/-- `β(x, m)` only depends on the coset of `x` modulo `H`. -/
theorem beta_eq_of_mk_eq {x y : T}
    (hxy : (QuotientGroup.mk x : T ⧸ H.subgroupOf T) = QuotientGroup.mk y) (m : H) :
    d.beta x m = d.beta y m := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hxy
  have hk : (x : E) * ((x⁻¹ * y : T) : E) * (x : E)⁻¹ ∈ H := by
    have := d.conj_mem_H hxy (T.inv_mem x.2)
    simpa only [inv_inv] using this
  have hy : y = ⟨_, d.H_le hk⟩ * x := Subtype.ext (by simp [mul_assoc])
  rw [hy]
  exact (d.beta_mul_left ⟨_, hk⟩ x m).symm

/-- An element of `T` outside `H` has a nontrivial commutator character with some `m ∈ H`. -/
theorem exists_beta_ne_one {y : T} (hy : (y : E) ∉ H) : ∃ m : H, d.beta y m ≠ 1 := by
  by_contra hcon
  push Not at hcon
  apply hy
  refine d.H_max _ y.2 fun h hh => ?_
  have h1 := hcon ⟨h, hh⟩
  have h2 : ⁅(y : E), h⁆ = 1 := d.eq_one_of_mem_Z _ (d.commutator_mem _ y.2 _ (d.H_le hh)) h1
  exact (commutatorElement_eq_one_iff_mul_comm).mp h2

/-- If `β(x, u) = β(x₀, u)` then `x x₀⁻¹` commutes with `u`. -/
theorem commute_of_beta_eq {x x₀ : T} {u : H} (h : d.beta x u = d.beta x₀ u) :
    (x * x₀⁻¹ : T) * ⟨u, d.H_le u.2⟩ = ⟨u, d.H_le u.2⟩ * (x * x₀⁻¹) := by
  have hc0 := d.commutator_mem _ x₀.2 _ (d.H_le u.2)
  have hc := d.commutator_mem _ x.2 _ (d.H_le u.2)
  have hinv : ⁅(x₀ : E)⁻¹, (u : E)⁆ = ⁅(x₀ : E), (u : E)⁆⁻¹ :=
    commutatorElement_inv_left_of_commute (d.Z_central _ hc0 _ (T.inv_mem x₀.2))
  have hmul : ⁅(x : E) * (x₀ : E)⁻¹, (u : E)⁆ = ⁅(x₀ : E), (u : E)⁆⁻¹ * ⁅(x : E), (u : E)⁆ := by
    rw [commutatorElement_mul_left_of_commute, hinv]
    rw [hinv]
    exact d.Z_central _ (Z.inv_mem hc0) _ x.2
  have hz : ⁅(x₀ : E), (u : E)⁆⁻¹ * ⁅(x : E), (u : E)⁆ ∈ Z := Z.mul_mem (Z.inv_mem hc0) hc
  have hone : ⁅(x₀ : E), (u : E)⁆⁻¹ * ⁅(x : E), (u : E)⁆ = 1 := by
    apply d.eq_one_of_mem_Z _ hz
    have e1 : (⟨⁅(x₀ : E), (u : E)⁆⁻¹ * ⁅(x : E), (u : E)⁆, d.Z_le_H hz⟩ : H) =
        (⟨⁅(x₀ : E), (u : E)⁆, d.Z_le_H hc0⟩ : H)⁻¹ * ⟨⁅(x : E), (u : E)⁆, d.Z_le_H hc⟩ := rfl
    rw [e1, map_mul, map_inv]
    change (d.beta x₀ u)⁻¹ * d.beta x u = 1
    rw [h, inv_mul_cancel]
  apply Subtype.ext
  change (x : E) * (x₀ : E)⁻¹ * u = u * ((x : E) * (x₀ : E)⁻¹)
  rw [← commutatorElement_eq_one_iff_mul_comm, hmul, hone]

/-- The inclusion of `H` in `T` is an open embedding. -/
theorem isOpenEmbedding_inclusion : IsOpenEmbedding (Subgroup.inclusion d.H_le) := by
  have hc : Continuous (Subgroup.inclusion d.H_le) :=
    continuous_subtype_val.subtype_mk _
  refine ⟨Topology.IsEmbedding.of_comp hc continuous_subtype_val ?_, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal
  · have : Set.range (Subgroup.inclusion d.H_le) = ((H.subgroupOf T : Subgroup T) : Set T) := by
      ext x
      simp only [Set.mem_range, SetLike.mem_coe, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [this]
    exact d.isOpen_H

/-- A neighbourhood of `1` in `H` is a neighbourhood of `1` in `T`. -/
theorem image_mem_nhds_one {A : Set H} (hA : A ∈ 𝓝 (1 : H)) :
    Subgroup.inclusion d.H_le '' A ∈ 𝓝 (1 : T) := by
  have := d.isOpenEmbedding_inclusion.image_mem_nhds.mpr hA
  simpa using this

/-- Small subgroups on which `χ'` is trivial. -/
theorem small_ker (U : Set T) (hU : U ∈ 𝓝 (1 : T)) : ∃ L : Subgroup T, (L : Set T) ⊆ U ∧
    (∀ u ∈ L, ∃ hu : (u : E) ∈ H, χ' ⟨u, hu⟩ = 1) ∧
    (∀ u ∈ L, AdelicGL.infinite K r (p u) = 1) ∧
    ∃ N ∈ 𝓝 (1 : T), ∀ y ∈ N, (AdelicGL.infinite K r (p y) = 1 → y ∈ L) ∧
      ∃ a : T, (a : E) ∈ P ∧ ∃ l ∈ L, y = a * l := by
  set A : Set H := {h | ‖((χ' h : ℂˣ) : ℂ) - 1‖ < 1 / 2}
  have hA : A ∈ 𝓝 (1 : H) := by
    have hcont : Continuous fun h : H => ‖((χ' h : ℂˣ) : ℂ) - 1‖ :=
      ((Units.continuous_val.comp d.continuous_χ').sub continuous_const).norm
    exact hcont.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp : ‖((χ' 1 : ℂˣ) : ℂ) - 1‖ < 1 / 2))
  obtain ⟨L, hLU, hLfin, N, hN, hNL⟩ :=
    d.small _ (inter_mem hU (d.image_mem_nhds_one hA))
  refine ⟨L, fun u hu => (hLU hu).1, fun u hu => ?_, hLfin, N, hN, hNL⟩
  obtain ⟨⟨k, hk⟩, -, hku⟩ := (hLU hu).2
  have hkH : (u : E) ∈ H := by
    rw [← hku]
    exact hk
  refine ⟨hkH, ?_⟩
  have hpow : ∀ n : ℕ, ‖((χ' ⟨u, hkH⟩ : ℂˣ) : ℂ) ^ n - 1‖ ≤ 1 / 2 := by
    intro n
    obtain ⟨⟨k', hk'⟩, hk'A, hk'u⟩ := (hLU (L.pow_mem hu n)).2
    have : (⟨u, hkH⟩ : H) ^ n = ⟨k', hk'⟩ := by
      apply Subtype.ext
      have := congrArg Subtype.val hk'u
      simp only [Subgroup.coe_inclusion] at this
      simp [this]
    rw [← Units.val_pow_eq_pow_val, ← map_pow, this]
    exact le_of_lt hk'A
  exact Units.ext (complex_eq_one_of_forall_norm_pow_sub_one_le (by norm_num) hpow)

/-- `β(x, m) = 1` for `x ∈ H`, since `H` is commutative. -/
theorem beta_of_mem_H {x : T} (hx : (x : E) ∈ H) (m : H) : d.beta x m = 1 := by
  have : (⟨⁅(x : E), (m : E)⁆, d.commutator_mem_H x.2 (d.H_le m.2)⟩ : H) = 1 :=
    Subtype.ext ((commutatorElement_eq_one_iff_mul_comm).mpr (d.H_comm _ hx _ m.2))
  simp only [beta, this, map_one]

/-- A function transforming on the left under `H` by `χ'` transforms on the right by
`β(x, m) χ'(m)`: `φ(x m) = β(x, m) χ'(m) φ(x)`. -/
theorem apply_mul_mem_H {φ : T → ℂ}
    (hφ : ∀ (m : H) (x : T), φ (⟨m, d.H_le m.2⟩ * x) = (χ' m : ℂ) * φ x) (x : T) (m : H) :
    φ (x * ⟨m, d.H_le m.2⟩) = ((d.beta x m : ℂˣ) : ℂ) * (χ' m : ℂ) * φ x := by
  have hc := d.commutator_mem_H x.2 (d.H_le m.2)
  calc φ (x * ⟨m, d.H_le m.2⟩)
      = φ (⟨((⟨⁅(x : E), (m : E)⁆, hc⟩ : H) : E), d.H_le hc⟩ * (⟨m, d.H_le m.2⟩ * x)) := by
        congr 1
        exact Subtype.ext (mul_eq_commutatorElement_mul _ _)
    _ = (χ' ⟨⁅(x : E), (m : E)⁆, hc⟩ : ℂ) * ((χ' m : ℂ) * φ x) := by rw [hφ, hφ]
    _ = ((d.beta x m : ℂˣ) : ℂ) * (χ' m : ℂ) * φ x := by
        simp only [beta]
        ring

omit d [TopologicalSpace E] in
theorem delta_of_mem {x : T} (hx : (x : E) ∈ H) : kpTorusDelta χ' x = χ' ⟨x, hx⟩ := by
  simp [kpTorusDelta, hx]

omit d [TopologicalSpace E] in
theorem delta_of_not_mem {x : T} (hx : (x : E) ∉ H) : kpTorusDelta χ' x = 0 := by
  simp [kpTorusDelta, hx]

/-- Elements of `T` near `1` with trivial archimedean component lie in `H`, with trivial value
of `χ'`. -/
theorem eventually_mem_H_and_eq_one : ∀ᶠ y : T in 𝓝 (1 : T), AdelicGL.infinite K r (p y) = 1 →
    ∃ hy : (y : E) ∈ H, χ' ⟨y, hy⟩ = 1 := by
  obtain ⟨L, -, hLker, -, N, hN, hNL⟩ := d.small_ker Set.univ Filter.univ_mem
  filter_upwards [hN] with y hy hyf
  exact hLker y ((hNL y hy).1 hyf)

omit d [TopologicalSpace E] in
/-- For `y ∈ H`, `x y ∈ H` if and only if `x ∈ H`. -/
theorem mul_mem_H_iff {x y : T} (hy : (y : E) ∈ H) : ((x * y : T) : E) ∈ H ↔ (x : E) ∈ H := by
  constructor
  · intro h
    have := H.mul_mem h (H.inv_mem hy)
    simpa using this
  · intro h
    exact H.mul_mem h hy

section TopologicalGroup

variable [IsTopologicalGroup E]

/-- `δ` is continuous. -/
theorem continuous_delta : Continuous (kpTorusDelta (T := T) χ') := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (x : E) ∈ H
  · have hcomp : kpTorusDelta χ' ∘ Subgroup.inclusion d.H_le = fun h : H => (χ' h : ℂ) := by
      funext h
      exact delta_of_mem h.2
    have hc : Continuous fun h : H => (χ' h : ℂ) := Units.continuous_val.comp d.continuous_χ'
    have h1 : ContinuousAt (kpTorusDelta χ' ∘ Subgroup.inclusion d.H_le) ⟨x, hx⟩ := by
      rw [hcomp]
      exact hc.continuousAt
    exact (d.isOpenEmbedding_inclusion.continuousAt_iff).mp h1
  · have hclosed : IsClosed ((H.subgroupOf T : Subgroup T) : Set T) :=
      Subgroup.isClosed_of_isOpen _ d.isOpen_H
    have hopen : IsOpen {y : T | (y : E) ∉ H} := by
      have := hclosed.isOpen_compl
      simpa [Set.compl_def, Subgroup.mem_subgroupOf] using this
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (delta_of_not_mem hy).symm

omit [IsTopologicalGroup E] in
/-- A function of finite level transforming on the left under `P` by `χ'` satisfies
`φ(x n) = χ'(n) φ(x)` for `n` in a neighbourhood of `1` contained in `H`. -/
theorem exists_nhds_apply_mul {φ : T → ℂ} (hφ : HasFiniteLevel (p.comp T.subtype) φ)
    (hP : ∀ (a : T) (ha : (a : E) ∈ P) (x : T), φ (a * x) = (χ' ⟨a, d.P_le_H ha⟩ : ℂ) * φ x) :
    ∃ N ∈ 𝓝 (1 : T), ∀ n ∈ N, ∃ hn : (n : E) ∈ H, ∀ x : T,
      φ (x * n) = (χ' ⟨n, hn⟩ : ℂ) * φ x := by
  obtain ⟨U, hU, hUφ⟩ := Filter.eventually_iff_exists_mem.mp hφ
  obtain ⟨L, hLU, hLker, hLfin, N, hN, hNL⟩ := d.small_ker U hU
  refine ⟨N, hN, fun n hn => ?_⟩
  obtain ⟨-, a, ha, l, hl, rfl⟩ := hNL n hn
  obtain ⟨hlH, hlχ⟩ := hLker l hl
  have hnH : ((a * l : T) : E) ∈ H := H.mul_mem (d.P_le_H ha) hlH
  refine ⟨hnH, fun x => ?_⟩
  have e1 : φ (x * (a * l)) = φ (x * a) := by
    rw [← mul_assoc]
    exact hUφ l (hLU hl) (hLfin l hl) (x * a)
  have e2 : x * a = a * x := Subtype.ext (d.P_central _ ha _ x.2).symm
  have e3 : (χ' ⟨((a * l : T) : E), hnH⟩ : ℂ) = χ' ⟨a, d.P_le_H ha⟩ := by
    have : (⟨((a * l : T) : E), hnH⟩ : H) = ⟨a, d.P_le_H ha⟩ * ⟨l, hlH⟩ := rfl
    rw [this, map_mul, hlχ, mul_one]
  rw [e1, e2, hP a ha x, e3]

/-- A function of finite level transforming on the left under `P` by `χ'` is continuous. -/
theorem continuous_of_hasFiniteLevel {φ : T → ℂ} (hφ : HasFiniteLevel (p.comp T.subtype) φ)
    (hP : ∀ (a : T) (ha : (a : E) ∈ P) (x : T), φ (a * x) = (χ' ⟨a, d.P_le_H ha⟩ : ℂ) * φ x) :
    Continuous φ := by
  obtain ⟨N, hN, hNφ⟩ := d.exists_nhds_apply_mul hφ hP
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : ContinuousAt (fun n : T => kpTorusDelta χ' n * φ x) 1 :=
    (d.continuous_delta.mul continuous_const).continuousAt
  have h2 : (fun n : T => kpTorusDelta χ' n * φ x) =ᶠ[𝓝 1] fun n => φ (x * n) := by
    filter_upwards [hN] with n hn
    obtain ⟨hnH, hn'⟩ := hNφ n hn
    rw [hn' x, delta_of_mem hnH]
  have h3 : ContinuousAt (fun n : T => φ (x * n)) 1 := h1.congr h2
  have h4 : φ = (fun n => φ (x * n)) ∘ fun y => x⁻¹ * y := by
    funext y
    simp
  rw [h4]
  exact ContinuousAt.comp_of_eq h3 (continuous_const.mul continuous_id).continuousAt
    (inv_mul_cancel x)

/-- `δ` lies in the functions induced from `χ'`. -/
theorem delta_mem : kpTorusDelta χ' ∈ kpTorusInducedFunctions p T H d.H_le χ' := by
  refine ⟨d.continuous_delta, ?_, fun m x => ?_⟩
  · filter_upwards [d.eventually_mem_H_and_eq_one] with y hy hyf e
    obtain ⟨hyH, hyχ⟩ := hy hyf
    by_cases he : (e : E) ∈ H
    · have heyH : ((e * y : T) : E) ∈ H := H.mul_mem he hyH
      rw [delta_of_mem heyH, delta_of_mem he]
      have : (⟨((e * y : T) : E), heyH⟩ : H) = ⟨e, he⟩ * ⟨y, hyH⟩ := rfl
      rw [this, map_mul, hyχ, mul_one]
    · have heyH : ((e * y : T) : E) ∉ H := fun h => he ((mul_mem_H_iff hyH).mp h)
      rw [delta_of_not_mem heyH, delta_of_not_mem he]
  · by_cases hx : (x : E) ∈ H
    · have hmx : ((⟨m, d.H_le m.2⟩ * x : T) : E) ∈ H := H.mul_mem m.2 hx
      rw [delta_of_mem hmx, delta_of_mem hx]
      have : (⟨((⟨m, d.H_le m.2⟩ * x : T) : E), hmx⟩ : H) = m * ⟨x, hx⟩ := rfl
      rw [this, map_mul, Units.val_mul]
    · have hmx : ((⟨m, d.H_le m.2⟩ * x : T) : E) ∉ H := by
        intro h
        apply hx
        have := H.mul_mem (H.inv_mem m.2) h
        simpa using this
      rw [delta_of_not_mem hmx, delta_of_not_mem hx, mul_zero]

end TopologicalGroup

/-- Finiteness of supports: for a neighbourhood `U` of `1` in `T`, there are finitely many
`y₁, …, y_k ∈ T` such that every function transforming on the left under `H` by `χ'` and right
invariant under the elements of `U` with trivial archimedean component vanishes outside the
cosets `H y_j`. -/
theorem exists_finset_of_rightInvariant (U : Set T) (hU : U ∈ 𝓝 (1 : T)) :
    ∃ F : Finset T, ∀ φ : T → ℂ,
      (∀ (m : H) (x : T), φ (⟨m, d.H_le m.2⟩ * x) = (χ' m : ℂ) * φ x) →
      (∀ u ∈ U, AdelicGL.infinite K r (p u) = 1 → ∀ e, φ (e * u) = φ e) →
      ∀ x, φ x ≠ 0 → ∃ y ∈ F, ((x * y⁻¹ : T) : E) ∈ H := by
  classical
  set A : Set T := {x | ∀ u ∈ U, ∀ hu : (u : E) ∈ H, AdelicGL.infinite K r (p u) = 1 →
    ((d.beta x ⟨u, hu⟩ : ℂˣ) : ℂ) * (χ' ⟨u, hu⟩ : ℂ) = 1} with hA
  have hmemA : ∀ φ : T → ℂ,
      (∀ (m : H) (x : T), φ (⟨m, d.H_le m.2⟩ * x) = (χ' m : ℂ) * φ x) →
      (∀ u ∈ U, AdelicGL.infinite K r (p u) = 1 → ∀ e, φ (e * u) = φ e) →
      ∀ x, φ x ≠ 0 → x ∈ A := by
    intro φ hφ hφU x hx u hu huH huf
    have h1 := d.apply_mul_mem_H hφ x ⟨u, huH⟩
    have h2 : φ (x * ⟨((⟨u, huH⟩ : H) : E), d.H_le huH⟩) = φ x := hφU u hu huf x
    rw [h2] at h1
    have h3 : (((d.beta x ⟨u, huH⟩ : ℂˣ) : ℂ) * (χ' ⟨u, huH⟩ : ℂ) - 1) * φ x = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hx)
  by_cases hne : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨F₀, hF₀⟩ := d.support U hU
    refine ⟨F₀.image (· * x₀), fun φ hφ hφU x hx => ?_⟩
    have hxA := hmemA φ hφ hφU x hx
    have hcomm : ∀ u ∈ U, (u : E) ∈ H → AdelicGL.infinite K r (p u) = 1 →
        x * x₀⁻¹ * u = u * (x * x₀⁻¹) := by
      intro u hu huH huf
      have e1 := hxA u hu huH huf
      have e2 := hx₀ u hu huH huf
      have hχ : (χ' ⟨u, huH⟩ : ℂ) ≠ 0 := Units.ne_zero _
      have hb : d.beta x ⟨u, huH⟩ = d.beta x₀ ⟨u, huH⟩ := by
        apply Units.ext
        have := e1.trans e2.symm
        exact mul_right_cancel₀ hχ this
      exact d.commute_of_beta_eq hb
    obtain ⟨y, hyF, hy⟩ := hF₀ (x * x₀⁻¹) hcomm
    refine ⟨y * x₀, Finset.mem_image_of_mem _ hyF, ?_⟩
    have : x * (y * x₀)⁻¹ = x * x₀⁻¹ * y⁻¹ := by group
    rw [this]
    exact hy
  · refine ⟨∅, fun φ hφ hφU x hx => ?_⟩
    exact absurd ⟨x, hmemA φ hφ hφU x hx⟩ hne

/-- Finiteness of supports of the functions induced from `χ'`: each of them vanishes outside
finitely many cosets of `H`. -/
theorem exists_finset_support {φ : T → ℂ}
    (hφ : HasFiniteLevel (p.comp T.subtype) φ)
    (hφH : ∀ (m : H) (x : T), φ (⟨m, d.H_le m.2⟩ * x) = (χ' m : ℂ) * φ x) :
    ∃ F : Finset T, ∀ x, φ x ≠ 0 → ∃ y ∈ F, ((x * y⁻¹ : T) : E) ∈ H := by
  obtain ⟨U, hU, hUφ⟩ := Filter.eventually_iff_exists_mem.mp hφ
  obtain ⟨F, hF⟩ := d.exists_finset_of_rightInvariant U hU
  exact ⟨F, hF φ hφH fun u hu huf e => hUφ u hu huf e⟩

section Irreducible

variable [IsTopologicalGroup E]

/-- The reduction step of the irreducibility proof: in a subrepresentation `W` of the functions
induced from `χ'`, an element `g` can be modified within `W` so as to vanish on the cosets
`H y` for the `y ∈ F` outside `H`, without changing it on `H` or enlarging its support. -/
theorem exists_mem_subrepresentation_eq_zero
    (W : Subrepresentation (kpTorusInducedRepresentation p T H d.H_le χ'))
    (g : kpTorusInducedFunctions p T H d.H_le χ') (hg : g ∈ W) (F : Finset T) :
    ∃ g' ∈ W, (∀ x : T, (x : E) ∈ H → (g' : T → ℂ) x = (g : T → ℂ) x) ∧
      (∀ y ∈ F, (y : E) ∉ H → ∀ x : T, ((x * y⁻¹ : T) : E) ∈ H → (g' : T → ℂ) x = 0) ∧
      (∀ x : T, (g : T → ℂ) x = 0 → (g' : T → ℂ) x = 0) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨g, hg, fun _ _ => rfl, fun y hy => absurd hy (Finset.notMem_empty y),
      fun _ h => h⟩
  | insert y F hyF ih =>
    obtain ⟨g₁, hg₁W, h1, h2, h3⟩ := ih
    by_cases hyH : (y : E) ∈ H
    · refine ⟨g₁, hg₁W, h1, fun y' hy' hy'H => ?_, h3⟩
      rcases Finset.mem_insert.mp hy' with rfl | hy'F
      · exact absurd hyH hy'H
      · exact h2 y' hy'F hy'H
    · obtain ⟨m, hm⟩ := d.exists_beta_ne_one hyH
      set b : ℂ := ((d.beta y m : ℂˣ) : ℂ) with hb
      set c : ℂ := (χ' m : ℂ) with hc
      have hb1 : (1 : ℂ) - b ≠ 0 := by
        intro h
        apply hm
        apply Units.ext
        rw [Units.val_one, ← hb]
        exact (sub_eq_zero.mp h).symm
      have hc0 : c ≠ 0 := Units.ne_zero _
      set g' : kpTorusInducedFunctions p T H d.H_le χ' :=
        (1 - b)⁻¹ • (c⁻¹ • kpTorusInducedRepresentation p T H d.H_le χ' ⟨m, d.H_le m.2⟩ g₁ -
          b • g₁) with hg'
      have hg'W : g' ∈ W := by
        refine W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem ?_ (W.toSubmodule.smul_mem _ hg₁W))
        exact W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hg₁W)
      have hval : ∀ x : T, (g' : T → ℂ) x =
          (1 - b)⁻¹ * (((d.beta x m : ℂˣ) : ℂ) - b) * (g₁ : T → ℂ) x := by
        intro x
        have e := d.apply_mul_mem_H g₁.2.2.2 x m
        simp only [hg', Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, kpTorusInducedRepresentation_apply, e]
        field_simp
        ring
      refine ⟨g', hg'W, fun x hx => ?_, fun y' hy' hy'H x hx => ?_, fun x hx => ?_⟩
      · rw [hval, d.beta_of_mem_H hx, Units.val_one, h1 x hx]
        field_simp
      · rcases Finset.mem_insert.mp hy' with rfl | hy'F
        · have hxy : x = ⟨((⟨((x * y'⁻¹ : T) : E), hx⟩ : H) : E), d.H_le hx⟩ * y' :=
            Subtype.ext (by simp)
          have hbeta : d.beta x m = d.beta y' m := by
            rw [hxy]
            exact d.beta_mul_left _ y' m
          rw [hval, hbeta, ← hb, sub_self, mul_zero, zero_mul]
        · rw [hval, h2 y' hy'F hy'H x hx, mul_zero]
      · rw [hval, h3 x hx, mul_zero]

/-- The function `δ` as an element of the functions induced from `χ'`. -/
def deltaInduced : kpTorusInducedFunctions p T H d.H_le χ' :=
  ⟨kpTorusDelta χ', d.delta_mem⟩

theorem deltaInduced_apply (x : T) : (d.deltaInduced : T → ℂ) x = kpTorusDelta χ' x := rfl

/-- A subrepresentation containing `δ` is everything. -/
theorem eq_top_of_deltaInduced_mem
    (W : Subrepresentation (kpTorusInducedRepresentation p T H d.H_le χ'))
    (hδ : d.deltaInduced ∈ W) : W = ⊤ := by
  classical
  have hall : ∀ (F : Finset T) (φ : kpTorusInducedFunctions p T H d.H_le χ'),
      (∀ x, (φ : T → ℂ) x ≠ 0 → ∃ y ∈ F, ((x * y⁻¹ : T) : E) ∈ H) → φ ∈ W := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro φ hφ
      have : φ = 0 := by
        apply Subtype.ext
        funext x
        by_contra hx
        obtain ⟨y, hy, -⟩ := hφ x hx
        exact Finset.notMem_empty y hy
      rw [this]
      exact W.toSubmodule.zero_mem
    | insert y F hyF ih =>
      intro φ hφ
      set ψ : kpTorusInducedFunctions p T H d.H_le χ' :=
        (φ : T → ℂ) y • kpTorusInducedRepresentation p T H d.H_le χ' y⁻¹ d.deltaInduced
        with hψ
      have hψW : ψ ∈ W :=
        W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hδ)
      have hψval : ∀ x, (ψ : T → ℂ) x = (φ : T → ℂ) y * kpTorusDelta χ' (x * y⁻¹) := by
        intro x
        rfl
      have hrest : φ - ψ ∈ W := by
        apply ih
        intro x hx
        by_cases hxy : ((x * y⁻¹ : T) : E) ∈ H
        · exfalso
          apply hx
          have e1 : (⟨((⟨((x * y⁻¹ : T) : E), hxy⟩ : H) : E), d.H_le hxy⟩ : T) * y = x :=
            Subtype.ext (by simp)
          have e2 := φ.2.2.2 ⟨_, hxy⟩ y
          rw [e1] at e2
          change (φ : T → ℂ) x - (ψ : T → ℂ) x = 0
          rw [hψval, delta_of_mem hxy, e2]
          ring
        · have hx' : (φ : T → ℂ) x ≠ 0 := by
            intro h0
            apply hx
            change (φ : T → ℂ) x - (ψ : T → ℂ) x = 0
            rw [hψval, delta_of_not_mem hxy, h0]
            ring
          obtain ⟨y', hy', hxy'⟩ := hφ x hx'
          rcases Finset.mem_insert.mp hy' with rfl | hy'F
          · exact absurd hxy' hxy
          · exact ⟨y', hy'F, hxy'⟩
      have : φ = (φ - ψ) + ψ := by abel
      rw [this]
      exact W.toSubmodule.add_mem hrest hψW
  apply Subrepresentation.toSubmodule_injective
  show W.toSubmodule = ⊤
  rw [Submodule.eq_top_iff']
  intro φ
  obtain ⟨F, hF⟩ := d.exists_finset_support φ.2.2.1 φ.2.2.2
  exact hall F φ hF

/-- A nonzero subrepresentation contains `δ`. -/
theorem deltaInduced_mem_of_ne_zero
    (W : Subrepresentation (kpTorusInducedRepresentation p T H d.H_le χ'))
    (g : kpTorusInducedFunctions p T H d.H_le χ') (hg : g ∈ W) (hg0 : g ≠ 0) :
    d.deltaInduced ∈ W := by
  classical
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, (g : T → ℂ) x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (Subtype.ext (funext h))
  set g₀ := kpTorusInducedRepresentation p T H d.H_le χ' x₀ g with hg₀
  have hg₀W : g₀ ∈ W := W.apply_mem_toSubmodule _ hg
  have hg₀1 : (g₀ : T → ℂ) 1 ≠ 0 := by
    change (g : T → ℂ) (1 * x₀) ≠ 0
    rwa [one_mul]
  obtain ⟨F, hF⟩ := d.exists_finset_support g₀.2.2.1 g₀.2.2.2
  obtain ⟨g', hg'W, h1, h2, h3⟩ := d.exists_mem_subrepresentation_eq_zero W g₀ hg₀W F
  have heq : d.deltaInduced = ((g₀ : T → ℂ) 1)⁻¹ • g' := by
    apply Subtype.ext
    funext x
    change kpTorusDelta χ' x = ((g₀ : T → ℂ) 1)⁻¹ * (g' : T → ℂ) x
    by_cases hx : (x : E) ∈ H
    · rw [h1 x hx, delta_of_mem hx]
      have e1 : (⟨((⟨x, hx⟩ : H) : E), d.H_le hx⟩ : T) * 1 = x := Subtype.ext (by simp)
      have e2 := g₀.2.2.2 ⟨x, hx⟩ 1
      rw [e1] at e2
      rw [e2]
      field_simp
    · rw [delta_of_not_mem hx]
      by_cases hgx : (g₀ : T → ℂ) x = 0
      · rw [h3 x hgx, mul_zero]
      · obtain ⟨y, hyF, hxy⟩ := hF x hgx
        have hyH : (y : E) ∉ H := by
          intro hyH
          apply hx
          have := H.mul_mem hxy hyH
          simpa using this
        rw [h2 y hyF hyH x hxy, mul_zero]
  rw [heq]
  exact W.toSubmodule.smul_mem _ hg'W

/-- The representation of `T` on the functions induced from `χ'` is irreducible. -/
theorem isIrreducible_H : (kpTorusInducedRepresentation p T H d.H_le χ').IsIrreducible := by
  have hδ0 : d.deltaInduced ≠ 0 := by
    intro h
    have := congrArg (fun φ : kpTorusInducedFunctions p T H d.H_le χ' => (φ : T → ℂ) 1) h
    simp only [deltaInduced_apply, delta_of_mem (x := 1) H.one_mem, Submodule.coe_zero,
      Pi.zero_apply] at this
    simp at this
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => hδ0 ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have hmem : d.deltaInduced ∈ (⊤ : Subrepresentation
        (kpTorusInducedRepresentation p T H d.H_le χ')) := Submodule.mem_top
    rw [← h] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  · by_cases hW : ∃ g ∈ W, g ≠ 0
    · obtain ⟨g, hgW, hg0⟩ := hW
      exact Or.inr (d.eq_top_of_deltaInduced_mem W (d.deltaInduced_mem_of_ne_zero W g hgW hg0))
    · push Not at hW
      left
      apply Subrepresentation.toSubmodule_injective
      show W.toSubmodule = ⊥
      exact (Submodule.eq_bot_iff _).mpr hW

end Irreducible

section Average

/-- `S ∩ H` is a normal subgroup of the commutative group `H`. -/
theorem normal_subgroupOf : (S.subgroupOf H).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have : ((g * n * g⁻¹ : H) : E) = n := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [d.H_comm _ g.2 _ n.2, mul_inv_cancel_right]
  rw [this]
  exact hn

theorem beta_one_right (x : T) : d.beta x 1 = 1 := by
  have : (⟨⁅(x : E), ((1 : H) : E)⁆, d.commutator_mem_H x.2 (d.H_le (1 : H).2)⟩ : H) = 1 :=
    Subtype.ext (by simp)
  simp only [beta, this, map_one]

/-- If `β(x, m) = 1` then `x` and `m` commute. -/
theorem commute_of_beta_eq_one {x : T} {m : H} (h : d.beta x m = 1) :
    (x : E) * m = m * x :=
  commutatorElement_eq_one_iff_mul_comm.mp
    (d.eq_one_of_mem_Z _ (d.commutator_mem _ x.2 _ (d.H_le m.2)) h)

/-- The integrand of the average at the coset of `h ∈ H` is `χ'(h)⁻¹ f(h x)`, for `f`
transforming on the left under `S` by `χ₀`. -/
theorem integrand_mk {f : T → ℂ}
    (hf : ∀ (s : S) (x : T), f (⟨s, d.S_le s.2⟩ * x) = (χ₀ s : ℂ) * f x) (x : T) (h : H) :
    kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk h) =
      (χ' h : ℂ)⁻¹ * f (⟨h, d.H_le h.2⟩ * x) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (S.subgroupOf H) h
  have hrep : kpCosetRepresentative H S (QuotientGroup.mk h) = h * k := hk
  have hkS : ((k : H) : E) ∈ S := k.2
  have hgen : ∀ r : H, kpCosetRepresentative H S (QuotientGroup.mk h) = r →
      kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk h) =
        (χ' r : ℂ)⁻¹ * f (⟨r, d.H_le r.2⟩ * x) := by
    intro r hr
    subst hr
    rfl
  rw [hgen _ hrep]
  have e1 : (⟨((h * k : H) : E), d.H_le (h * k : H).2⟩ : T) * x =
      ⟨(((⟨(k : H), hkS⟩ : S)) : E), d.S_le hkS⟩ * (⟨h, d.H_le h.2⟩ * x) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [d.H_comm _ h.2 _ (k : H).2, mul_assoc]
  have e3 : (χ₀ ⟨((k : H) : E), hkS⟩ : ℂ) = χ' k := by
    rw [d.agree _ hkS (k : H).2]
  rw [e1, hf, e3, map_mul, Units.val_mul]
  have h1 : (χ' h : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (χ' k : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

/-- Left translation of the argument by `m ∈ H` multiplies the integrand by `χ'(m)` and
translates the coset by `m`. -/
theorem integrand_mul_left {f : T → ℂ}
    (hf : ∀ (s : S) (x : T), f (⟨s, d.S_le s.2⟩ * x) = (χ₀ s : ℂ) * f x) (m : H) (x : T)
    (q : H ⧸ S.subgroupOf H) :
    kpTorusAverageIntegrand T H S d.H_le χ' f (⟨m, d.H_le m.2⟩ * x) q =
      (χ' m : ℂ) * kpTorusAverageIntegrand T H S d.H_le χ' f x (m • q) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, d.integrand_mk hf, d.integrand_mk hf]
  have e1 : (⟨h, d.H_le h.2⟩ : T) * (⟨m, d.H_le m.2⟩ * x) =
      ⟨((m * h : H) : E), d.H_le (m * h).2⟩ * x := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← mul_assoc, d.H_comm _ h.2 _ m.2]
  rw [e1, map_mul, Units.val_mul]
  have h1 : (χ' m : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (χ' h : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

/-- The integrand at `s x` for `s ∈ S`: `χ₀(s) γ_s(q)` times the integrand at `x`. -/
theorem integrand_mul_S {f : T → ℂ}
    (hf : ∀ (s : S) (x : T), f (⟨s, d.S_le s.2⟩ * x) = (χ₀ s : ℂ) * f x) (s : S) (x : T)
    (h : H) :
    kpTorusAverageIntegrand T H S d.H_le χ' f (⟨s, d.S_le s.2⟩ * x) (QuotientGroup.mk h) =
      (χ₀ s : ℂ) * ((χ' ⟨⁅(h : E), (s : E)⁆, d.commutator_mem_H (d.H_le h.2) (d.S_le s.2)⟩ : ℂ) *
        kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk h)) := by
  rw [d.integrand_mk hf, d.integrand_mk hf]
  have hc := d.commutator_mem _ (d.H_le h.2) _ (d.S_le s.2)
  obtain ⟨σ, hσ⟩ : ∃ σ : S, (σ : E) = ⁅(h : E), (s : E)⁆ * s :=
    ⟨⟨_, S.mul_mem (d.Z_le_S hc) s.2⟩, rfl⟩
  have e1 : (⟨h, d.H_le h.2⟩ : T) * (⟨s, d.S_le s.2⟩ * x) =
      ⟨σ, d.S_le σ.2⟩ * (⟨h, d.H_le h.2⟩ * x) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, hσ]
    rw [← mul_assoc, mul_eq_commutatorElement_mul (h : E) (s : E)]
    simp only [mul_assoc]
  have e2 : σ = ⟨⁅(h : E), (s : E)⁆, d.Z_le_S hc⟩ * s := Subtype.ext (by simp [hσ])
  rw [e1, hf, e2, map_mul, Units.val_mul,
    d.agree _ (d.Z_le_S hc) (d.commutator_mem_H (d.H_le h.2) (d.S_le s.2))]
  ring

/-- The average is a function of finite level if `f` is. -/
theorem average_hasFiniteLevel [MeasurableSpace (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) {f : T → ℂ}
    (hfl : HasFiniteLevel (p.comp T.subtype) f) :
    HasFiniteLevel (p.comp T.subtype) (kpTorusAverage T H S d.H_le χ' μ f) := by
  refine Filter.Eventually.mono hfl fun y hy hyinf e => ?_
  unfold kpTorusAverage
  congr 1
  funext q
  simp only [kpTorusAverageIntegrand]
  rw [← mul_assoc, hy hyinf]

/-- `χ₀` and `χ'` determine the same value at `s m = s' m'`. -/
theorem sh_value_eq {s s' : S} {m m' : H} (h : (s : E) * m = s' * m') :
    (χ₀ s : ℂ) * χ' m = χ₀ s' * χ' m' := by
  have hk : (s' : E)⁻¹ * s = m' * (m : E)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have hkS : (s' : E)⁻¹ * s ∈ S := S.mul_mem (S.inv_mem s'.2) s.2
  have hkH : (s' : E)⁻¹ * s ∈ H := by
    rw [hk]
    exact H.mul_mem m'.2 (H.inv_mem m.2)
  have e1 : s = s' * ⟨_, hkS⟩ := Subtype.ext (by simp)
  have e2 : m' = ⟨_, hkH⟩ * m := Subtype.ext (by simp [hk])
  rw [e1, e2, map_mul, map_mul, Units.val_mul, Units.val_mul, d.agree _ hkS hkH]
  ring

theorem sh_apply (s : S) (m : H) :
    kpTorusSHFunction χ₀ χ' (⟨(s : E) * m, T.mul_mem (d.S_le s.2) (d.H_le m.2)⟩ : T) =
      (χ₀ s : ℂ) * χ' m := by
  have hx : ∃ a : S × H,
      (((⟨(s : E) * m, T.mul_mem (d.S_le s.2) (d.H_le m.2)⟩ : T)) : E) = a.1 * a.2 :=
    ⟨(s, m), rfl⟩
  rw [kpTorusSHFunction, dite_eq_left_of_eq_true (eq_true hx)]
  exact d.sh_value_eq hx.choose_spec.symm

omit d [TopologicalSpace E] in
theorem sh_of_not {x : T} (hx : ¬∃ a : S × H, (x : E) = a.1 * a.2) :
    kpTorusSHFunction χ₀ χ' x = 0 := by
  rw [kpTorusSHFunction, dite_eq_right_of_eq_false (eq_false hx)]

theorem sh_mul_left (s : S) (x : T) :
    kpTorusSHFunction χ₀ χ' (⟨s, d.S_le s.2⟩ * x) = (χ₀ s : ℂ) * kpTorusSHFunction χ₀ χ' x := by
  by_cases hx : ∃ a : S × H, (x : E) = a.1 * a.2
  · obtain ⟨⟨s', m⟩, hx'⟩ := hx
    have e1 : x = ⟨(s' : E) * m, T.mul_mem (d.S_le s'.2) (d.H_le m.2)⟩ := Subtype.ext hx'
    have e2 : (⟨s, d.S_le s.2⟩ : T) * x =
        ⟨((s * s' : S) : E) * m, T.mul_mem (d.S_le (s * s').2) (d.H_le m.2)⟩ := by
      apply Subtype.ext
      simp [hx', mul_assoc]
    rw [e2, d.sh_apply, e1, d.sh_apply, map_mul, Units.val_mul, mul_assoc]
  · have hx' : ¬∃ a : S × H, (((⟨s, d.S_le s.2⟩ * x : T)) : E) = a.1 * a.2 := by
      rintro ⟨⟨s', m⟩, h⟩
      apply hx
      refine ⟨⟨s⁻¹ * s', m⟩, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h ⊢
      rw [mul_assoc, ← h, inv_mul_cancel_left]
    rw [sh_of_not hx', sh_of_not hx, mul_zero]

theorem sh_one : kpTorusSHFunction (T := T) χ₀ χ' 1 = 1 := by
  have : (1 : T) = ⟨((1 : S) : E) * ((1 : H) : E),
      T.mul_mem (d.S_le (1 : S).2) (d.H_le (1 : H).2)⟩ := Subtype.ext (by simp)
  rw [this, d.sh_apply, map_one, map_one, Units.val_one, one_mul]

/-- `S ∩ H`-cosets of `H`: the value `χ'(⁅h, s⁆)` for `s ∈ S` and the representative `h` of `q`. -/
def gamma (s : S) (q : H ⧸ S.subgroupOf H) : ℂ :=
  (χ' ⟨⁅((kpCosetRepresentative H S q : H) : E), (s : E)⁆,
    d.commutator_mem_H (d.H_le (kpCosetRepresentative H S q).2) (d.S_le s.2)⟩ : ℂ)

theorem gamma_mk (s : S) (h : H) : d.gamma s (QuotientGroup.mk h) =
    (χ' ⟨⁅(h : E), (s : E)⁆, d.commutator_mem_H (d.H_le h.2) (d.S_le s.2)⟩ : ℂ) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (S.subgroupOf H) h
  have hrep : kpCosetRepresentative H S (QuotientGroup.mk h) = h * k := hk
  have hkS : ((k : H) : E) ∈ S := k.2
  have hE : ⁅((kpCosetRepresentative H S (QuotientGroup.mk h) : H) : E), (s : E)⁆ =
      ⁅(h : E), (s : E)⁆ := by
    rw [hrep, Subgroup.coe_mul, commutatorElement_mul_left_of_commute
      (d.commutator_central (d.H_le (k : H).2) (d.S_le s.2) (d.H_le h.2)),
      commutatorElement_eq_one_iff_mul_comm.mpr (d.S_comm _ hkS _ s.2), one_mul]
  have e : (⟨⁅((kpCosetRepresentative H S (QuotientGroup.mk h) : H) : E), (s : E)⁆,
      d.commutator_mem_H (d.H_le (kpCosetRepresentative H S (QuotientGroup.mk h)).2)
        (d.S_le s.2)⟩ : H) =
      ⟨⁅(h : E), (s : E)⁆, d.commutator_mem_H (d.H_le h.2) (d.S_le s.2)⟩ := Subtype.ext hE
  unfold gamma
  rw [e]

theorem gamma_mul (s s' : S) (q : H ⧸ S.subgroupOf H) :
    d.gamma (s * s') q = d.gamma s q * d.gamma s' q := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  rw [d.gamma_mk, d.gamma_mk, d.gamma_mk]
  have e : (⟨⁅(h : E), ((s * s' : S) : E)⁆,
      d.commutator_mem_H (d.H_le h.2) (d.S_le (s * s').2)⟩ : H) =
      ⟨⁅(h : E), (s : E)⁆, d.commutator_mem_H (d.H_le h.2) (d.S_le s.2)⟩ *
      ⟨⁅(h : E), (s' : E)⁆, d.commutator_mem_H (d.H_le h.2) (d.S_le s'.2)⟩ :=
    Subtype.ext (commutatorElement_mul_right_of_commute
      (d.commutator_central (d.H_le h.2) (d.S_le s'.2) (d.S_le s.2)))
  rw [e, map_mul, Units.val_mul]

theorem gamma_one (q : H ⧸ S.subgroupOf H) : d.gamma 1 q = 1 := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  rw [d.gamma_mk]
  have e : (⟨⁅(h : E), ((1 : S) : E)⁆, d.commutator_mem_H (d.H_le h.2) (d.S_le (1 : S).2)⟩ :
      H) = 1 := Subtype.ext (by simp)
  rw [e, map_one, Units.val_one]

theorem gamma_mk_one (s : S) : d.gamma s (QuotientGroup.mk 1) = 1 := by
  rw [d.gamma_mk]
  have e : (⟨⁅((1 : H) : E), (s : E)⁆, d.commutator_mem_H (d.H_le (1 : H).2) (d.S_le s.2)⟩ :
      H) = 1 := Subtype.ext (by simp)
  rw [e, map_one, Units.val_one]

/-- `χ'` takes values in the `|Z|`-th roots of unity on `Z`. -/
theorem pow_card_eq_one (x : E) (hx : x ∈ Z) :
    (χ' ⟨x, d.Z_le_H hx⟩ : ℂ) ^ Nat.card Z = 1 := by
  have h1 : ((⟨x, hx⟩ : Z) ^ Nat.card Z) = 1 := pow_card_eq_one'
  have h2 : (⟨x, d.Z_le_H hx⟩ : H) ^ Nat.card Z = 1 := by
    apply Subtype.ext
    have := congrArg Subtype.val h1
    rw [Subgroup.coe_pow] at this ⊢
    exact this
  rw [← Units.val_pow_eq_pow_val, ← map_pow, h2, map_one, Units.val_one]

theorem gamma_pow (s : S) (q : H ⧸ S.subgroupOf H) : d.gamma s q ^ Nat.card Z = 1 :=
  d.pow_card_eq_one _
    (d.commutator_mem _ (d.H_le (kpCosetRepresentative H S q).2) _ (d.S_le s.2))

/-- A coset on which all `γ_s` are trivial is the trivial coset, since `S` is maximal
commutative. -/
theorem eq_one_of_forall_gamma_eq_one {q : H ⧸ S.subgroupOf H} (hq : ∀ s : S, d.gamma s q = 1) :
    q = QuotientGroup.mk 1 := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  have hS : (h : E) ∈ S := by
    refine d.S_max _ (d.H_le h.2) fun s hs => ?_
    have h1 := hq ⟨s, hs⟩
    rw [d.gamma_mk] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp
      (d.eq_one_of_mem_Z _ (d.commutator_mem _ (d.H_le h.2) _ (d.S_le hs)) (Units.ext h1))
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp [hS]

/-- The subgroup of `H` under whose left translations the integrand at `x` is invariant. -/
def integrandStabilizer (f : T → ℂ) (x : T) : Subgroup H where
  carrier := {a | ∀ b : H,
    kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk (a * b)) =
      kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk b)}
  mul_mem' := by
    intro a a' ha ha' b
    rw [mul_assoc, ha, ha']
  one_mem' := by
    intro b
    rw [one_mul]
  inv_mem' := by
    intro a ha b
    rw [← ha (a⁻¹ * b), mul_inv_cancel_left]

theorem mem_integrandStabilizer {f : T → ℂ} {x : T} {a : H} :
    a ∈ d.integrandStabilizer f x ↔ ∀ b : H,
      kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk (a * b)) =
        kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk b) :=
  Iff.rfl

/-- `S ∩ H` stabilizes the integrand. -/
theorem le_integrandStabilizer (f : T → ℂ) (x : T) :
    S.subgroupOf H ≤ d.integrandStabilizer f x := by
  intro a ha b
  have : a * b = b * a := Subtype.ext (d.H_comm _ a.2 _ b.2)
  show kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk (a * b)) =
    kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk b)
  rw [this, QuotientGroup.mk_mul_of_mem b ha]

section TopologicalGroup

variable [IsTopologicalGroup E]

omit [IsTopologicalGroup E] in
/-- `χ'` is locally constant along a continuous map into `Z`. -/
theorem isLocallyConstant_comp {X : Type*} [TopologicalSpace X] {c : X → H} (hc : Continuous c)
    (hcZ : ∀ y, ((c y : H) : E) ∈ Z) : IsLocallyConstant fun y => (χ' (c y) : ℂ) := by
  have : Finite Z := d.Z_finite.to_subtype
  refine isLocallyConstant_of_continuous_of_finite_range
    (Units.continuous_val.comp (d.continuous_χ'.comp hc)) ?_
  refine (Set.finite_range fun z : Z => (χ' ⟨z, d.Z_le_H z.2⟩ : ℂ)).subset ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨c y, hcZ y⟩, rfl⟩

/-- `m ↦ β(x, m)` is locally constant. -/
theorem isLocallyConstant_beta (x : T) : IsLocallyConstant fun m : H => (d.beta x m : ℂ) := by
  refine d.isLocallyConstant_comp (c := fun m : H => (⟨⁅(x : E), (m : E)⁆,
    d.commutator_mem_H x.2 (d.H_le m.2)⟩ : H)) ?_ fun m => d.commutator_mem _ x.2 _ (d.H_le m.2)
  refine Continuous.subtype_mk ?_ _
  simp only [commutatorElement_def]
  exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
    continuous_subtype_val.inv

theorem isLocallyConstant_gamma (s : S) : IsLocallyConstant (d.gamma s) := by
  apply isLocallyConstant_of_comp_mk
  have hfun : d.gamma s ∘ QuotientGroup.mk = fun h : H =>
      (χ' ⟨⁅(h : E), (s : E)⁆, d.commutator_mem_H (d.H_le h.2) (d.S_le s.2)⟩ : ℂ) := by
    funext h
    exact d.gamma_mk s h
  rw [hfun]
  refine d.isLocallyConstant_comp (c := fun h : H => (⟨⁅(h : E), (s : E)⁆,
    d.commutator_mem_H (d.H_le h.2) (d.S_le s.2)⟩ : H)) ?_
    fun h => d.commutator_mem _ (d.H_le h.2) _ (d.S_le s.2)
  refine Continuous.subtype_mk ?_ _
  simp only [commutatorElement_def]
  exact ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv).mul
    continuous_const

/-- For `f` induced from `χ₀`, the integrand `q ↦ χ'(h)⁻¹ f(h x)` is invariant under right
multiplication of `h` by the elements of a neighbourhood of `1` in `H`. -/
theorem eventually_integrand_mul {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) (x : T) :
    ∀ᶠ v : H in 𝓝 1, ∀ h : H,
      kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk (h * v)) =
        kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk h) := by
  obtain ⟨-, hfl, hfS⟩ := hf
  have hP : ∀ (a : T) (ha : (a : E) ∈ P) (y : T),
      f (a * y) = (χ' ⟨a, d.P_le_H ha⟩ : ℂ) * f y := by
    intro a ha y
    rw [← d.agree _ (d.P_le_S ha) (d.P_le_H ha)]
    exact hfS ⟨a, d.P_le_S ha⟩ y
  obtain ⟨N, hN, hNf⟩ := d.exists_nhds_apply_mul hfl hP
  have h1 : ∀ᶠ v : H in 𝓝 1, Subgroup.inclusion d.H_le v ∈ N :=
    d.isOpenEmbedding_inclusion.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_one]; exact hN)
  have h2 := (IsLocallyConstant.iff_eventually_eq _).mp (d.isLocallyConstant_beta x) 1
  filter_upwards [h1, h2] with v hv1 hv2 h
  have hb : d.beta x v = 1 := by
    rw [d.beta_one_right] at hv2
    exact Units.ext hv2
  obtain ⟨hvH, hv⟩ := hNf _ hv1
  have e1 : (⟨((h * v : H) : E), d.H_le (h * v).2⟩ : T) * x =
      (⟨h, d.H_le h.2⟩ * x) * Subgroup.inclusion d.H_le v := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inclusion]
    rw [mul_assoc, mul_assoc, d.commute_of_beta_eq_one hb]
  have e2 : (χ' ⟨((Subgroup.inclusion d.H_le v : T) : E), hvH⟩ : ℂ) = χ' v := rfl
  rw [d.integrand_mk hfS, d.integrand_mk hfS, e1, hv, e2, map_mul, Units.val_mul]
  have h3 : (χ' h : ℂ) ≠ 0 := Units.ne_zero _
  have h4 : (χ' v : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

/-- For `f` induced from `χ₀`, the integrand `q ↦ χ'(h)⁻¹ f(h x)` is locally constant on
`H / (S ∩ H)`. -/
theorem isLocallyConstant_integrand {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) (x : T) :
    IsLocallyConstant (kpTorusAverageIntegrand T H S d.H_le χ' f x) := by
  apply isLocallyConstant_of_comp_mk
  rw [IsLocallyConstant.iff_eventually_eq]
  intro h
  rw [← map_mul_left_nhds_one h, Filter.eventually_map]
  filter_upwards [d.eventually_integrand_mul hf x] with v hv
  exact hv h

/-- The integrand is integrable. -/
theorem integrable_integrand [MeasurableSpace (H ⧸ S.subgroupOf H)]
    [OpensMeasurableSpace (H ⧸ S.subgroupOf H)] [CompactSpace (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) [IsFiniteMeasure μ] {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) (x : T) :
    Integrable (kpTorusAverageIntegrand T H S d.H_le χ' f x) μ :=
  integrable_of_continuous_of_compactSpace μ (d.isLocallyConstant_integrand hf x).continuous

/-- The average transforms on the left under `H` by `χ'`. -/
theorem average_mul_left [MeasurableSpace (H ⧸ S.subgroupOf H)]
    [BorelSpace (H ⧸ S.subgroupOf H)] (μ : Measure (H ⧸ S.subgroupOf H))
    [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ] {f : T → ℂ}
    (hf : ∀ (s : S) (x : T), f (⟨s, d.S_le s.2⟩ * x) = (χ₀ s : ℂ) * f x) (m : H) (x : T) :
    kpTorusAverage T H S d.H_le χ' μ f (⟨m, d.H_le m.2⟩ * x) =
      (χ' m : ℂ) * kpTorusAverage T H S d.H_le χ' μ f x := by
  unfold kpTorusAverage
  simp_rw [d.integrand_mul_left hf m x]
  rw [integral_const_mul, integral_smul_eq_self]

/-- The average of a function induced from `χ₀` is induced from `χ'`. -/
theorem average_mem [MeasurableSpace (H ⧸ S.subgroupOf H)]
    [BorelSpace (H ⧸ S.subgroupOf H)] (μ : Measure (H ⧸ S.subgroupOf H))
    [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ] {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) :
    kpTorusAverage T H S d.H_le χ' μ f ∈ kpTorusInducedFunctions p T H d.H_le χ' := by
  obtain ⟨-, hfl, hfS⟩ := hf
  have hlev := d.average_hasFiniteLevel μ hfl
  refine ⟨d.continuous_of_hasFiniteLevel hlev fun a ha x => ?_, hlev,
    fun m x => d.average_mul_left μ hfS m x⟩
  exact d.average_mul_left μ hfS ⟨a, d.P_le_H ha⟩ x

/-- The function `s m ↦ χ₀(s) χ'(m)` on `S H`, `0` off `S H`, is induced from `χ₀`. -/
theorem sh_mem : kpTorusSHFunction χ₀ χ' ∈ kpTorusInducedFunctions p T S d.S_le χ₀ := by
  have hlev : HasFiniteLevel (p.comp T.subtype) (kpTorusSHFunction χ₀ χ') := by
    refine Filter.Eventually.mono d.eventually_mem_H_and_eq_one fun y hy hyinf e => ?_
    obtain ⟨hyH, hyχ⟩ := hy hyinf
    by_cases he : ∃ a : S × H, (e : E) = a.1 * a.2
    · obtain ⟨⟨s, m⟩, he'⟩ := he
      have e1 : e = ⟨(s : E) * m, T.mul_mem (d.S_le s.2) (d.H_le m.2)⟩ := Subtype.ext he'
      have e2 : e * y = ⟨(s : E) * ((m * ⟨y, hyH⟩ : H) : E),
          T.mul_mem (d.S_le s.2) (d.H_le (m * ⟨y, hyH⟩).2)⟩ := by
        apply Subtype.ext
        simp [he', mul_assoc]
      rw [e2, d.sh_apply, e1, d.sh_apply, map_mul, hyχ, mul_one]
    · have he' : ¬∃ a : S × H, ((e * y : T) : E) = a.1 * a.2 := by
        rintro ⟨⟨s, m⟩, h⟩
        apply he
        refine ⟨⟨s, m * ⟨y, hyH⟩⁻¹⟩, ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h ⊢
        rw [← mul_assoc, ← h, mul_inv_cancel_right]
      rw [sh_of_not he', sh_of_not he]
  refine ⟨d.continuous_of_hasFiniteLevel hlev fun a ha x => ?_, hlev, d.sh_mul_left⟩
  have := d.sh_mul_left ⟨a, d.P_le_S ha⟩ x
  rw [d.agree _ (d.P_le_S ha) (d.P_le_H ha)] at this
  exact this

/-- An `H`-invariant probability measure on the compact quotient `H / (S ∩ H)`. -/
theorem exists_invariant_probabilityMeasure [MeasurableSpace (H ⧸ S.subgroupOf H)]
    [BorelSpace (H ⧸ S.subgroupOf H)] [CompactSpace (H ⧸ S.subgroupOf H)] :
    ∃ μ : Measure (H ⧸ S.subgroupOf H), IsProbabilityMeasure μ ∧
      SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ := by
  have : (S.subgroupOf H).Normal := d.normal_subgroupOf
  refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, ⟨?_⟩⟩
  · have := Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (H ⧸ S.subgroupOf H)))
    simpa using this
  · intro c A _
    have hfun : (fun x : H ⧸ S.subgroupOf H => c • x) =
        fun x => (QuotientGroup.mk c : H ⧸ S.subgroupOf H) * x := by
      funext x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul]
    rw [hfun]
    exact measure_preimage_mul _ _ _

/-- The stabilizer of the integrand is open. -/
theorem isOpen_integrandStabilizer {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) (x : T) :
    IsOpen (d.integrandStabilizer f x : Set H) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  refine Filter.mem_of_superset (d.eventually_integrand_mul hf x) fun v hv b => ?_
  have : v * b = b * v := Subtype.ext (d.H_comm _ v.2 _ b.2)
  show kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk (v * b)) =
    kpTorusAverageIntegrand T H S d.H_le χ' f x (QuotientGroup.mk b)
  rw [this]
  exact hv b

/-- The stabilizer of the integrand has finite index when `H / (S ∩ H)` is compact. -/
theorem finite_quotient_integrandStabilizer [CompactSpace (H ⧸ S.subgroupOf H)] {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) (x : T) :
    Finite (H ⧸ d.integrandStabilizer f x) :=
  finite_quotient_of_isOpen (d.le_integrandStabilizer f x) (d.isOpen_integrandStabilizer hf x)

/-- The average is a finite average over representatives of `H` modulo the stabilizer of the
integrand, for every `H`-invariant probability measure. -/
theorem average_eq_sum [MeasurableSpace (H ⧸ S.subgroupOf H)]
    [BorelSpace (H ⧸ S.subgroupOf H)] [CompactSpace (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ] {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) (x : T)
    [Fintype (H ⧸ d.integrandStabilizer f x)] :
    kpTorusAverage T H S d.H_le χ' μ f x =
      (Fintype.card (H ⧸ d.integrandStabilizer f x) : ℂ)⁻¹ *
        ∑ c : H ⧸ d.integrandStabilizer f x, (χ' c.out : ℂ)⁻¹ *
          f (⟨c.out, d.H_le c.out.2⟩ * x) := by
  unfold kpTorusAverage
  rw [integral_eq_sum_of_smul_invariant (fun a b => Subtype.ext (d.H_comm _ a.2 _ b.2)) μ
    (G₁ := d.integrandStabilizer f x) (d.integrable_integrand μ hf x)
    fun a ha b => (d.mem_integrandStabilizer.mp ha) b]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  exact d.integrand_mk hf.2.2 x _

/-- The average does not depend on the `H`-invariant probability measure. -/
theorem average_eq_average [MeasurableSpace (H ⧸ S.subgroupOf H)]
    [BorelSpace (H ⧸ S.subgroupOf H)] [CompactSpace (H ⧸ S.subgroupOf H)]
    (μ μ' : Measure (H ⧸ S.subgroupOf H)) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ]
    [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ'] {f : T → ℂ}
    (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) :
    kpTorusAverage T H S d.H_le χ' μ f = kpTorusAverage T H S d.H_le χ' μ' f := by
  funext x
  have := d.finite_quotient_integrandStabilizer hf x
  let := Fintype.ofFinite (H ⧸ d.integrandStabilizer f x)
  rw [d.average_eq_sum μ hf x, d.average_eq_sum μ' hf x]

section Measure

variable [MeasurableSpace (H ⧸ S.subgroupOf H)] [BorelSpace (H ⧸ S.subgroupOf H)]
  [CompactSpace (H ⧸ S.subgroupOf H)] (μ : Measure (H ⧸ S.subgroupOf H)) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ]

/-- The average `kpTorusAverage` as a linear map from the functions induced from `χ₀` to the
functions induced from `χ'`. -/
def averageMap :
    kpTorusInducedFunctions p T S d.S_le χ₀ →ₗ[ℂ] kpTorusInducedFunctions p T H d.H_le χ' where
  toFun f := ⟨kpTorusAverage T H S d.H_le χ' μ f, d.average_mem μ f.2⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change ∫ q, kpTorusAverageIntegrand T H S d.H_le χ' ((f : T → ℂ) + g) x q ∂μ =
      ∫ q, kpTorusAverageIntegrand T H S d.H_le χ' f x q ∂μ +
        ∫ q, kpTorusAverageIntegrand T H S d.H_le χ' g x q ∂μ
    rw [← integral_add (d.integrable_integrand μ f.2 x) (d.integrable_integrand μ g.2 x)]
    congr 1
    funext q
    simp only [kpTorusAverageIntegrand, Pi.add_apply]
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change ∫ q, kpTorusAverageIntegrand T H S d.H_le χ' (c • (f : T → ℂ)) x q ∂μ =
      c * ∫ q, kpTorusAverageIntegrand T H S d.H_le χ' f x q ∂μ
    rw [← integral_const_mul]
    congr 1
    funext q
    simp only [kpTorusAverageIntegrand, Pi.smul_apply, smul_eq_mul]
    ring

theorem averageMap_apply (f : kpTorusInducedFunctions p T S d.S_le χ₀) :
    ((d.averageMap μ f : kpTorusInducedFunctions p T H d.H_le χ') : T → ℂ) =
      kpTorusAverage T H S d.H_le χ' μ f :=
  rfl

/-- The average commutes with right translations. -/
theorem averageMap_comm (y : T) (f : kpTorusInducedFunctions p T S d.S_le χ₀) :
    d.averageMap μ (kpTorusInducedRepresentation p T S d.S_le χ₀ y f) =
      kpTorusInducedRepresentation p T H d.H_le χ' y (d.averageMap μ f) := by
  apply Subtype.ext
  funext x
  change ∫ q, kpTorusAverageIntegrand T H S d.H_le χ' (fun z => (f : T → ℂ) (z * y)) x q ∂μ =
    ∫ q, kpTorusAverageIntegrand T H S d.H_le χ' f (x * y) q ∂μ
  congr 1
  funext q
  simp only [kpTorusAverageIntegrand, mul_assoc]

/-- The average is injective: a finite Fourier argument on the compact group `H / (S ∩ H)` with
the characters `γ_s`, `s ∈ S`, which separate its points. -/
theorem averageMap_injective : Function.Injective (d.averageMap μ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf0
  apply Subtype.ext
  funext x₀
  have hfS := f.2.2.2
  have hF : ∀ x, kpTorusAverage T H S d.H_le χ' μ f x = 0 := fun x =>
    congrFun (congrArg Subtype.val hf0) x
  have h1 : (f : T → ℂ) x₀ =
      kpTorusAverageIntegrand T H S d.H_le χ' f x₀ (QuotientGroup.mk 1) := by
    rw [d.integrand_mk hfS, show (⟨((1 : H) : E), d.H_le (1 : H).2⟩ : T) = 1 from rfl, one_mul,
      map_one, Units.val_one, inv_one, one_mul]
  rw [h1]
  have : Finite Z := d.Z_finite.to_subtype
  let M : Submonoid (H ⧸ S.subgroupOf H → ℂ) :=
    { carrier := {φ | ∃ s : S, φ = d.gamma s}
      mul_mem' := by
        rintro _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
        exact ⟨s * s', (funext fun q => d.gamma_mul s s' q).symm⟩
      one_mem' := ⟨1, (funext fun q => d.gamma_one q).symm⟩ }
  refine eq_zero_of_forall_integral_mul_eq_zero μ
    (fun U hU hne => measure_ne_zero_of_isOpen μ hU hne)
    (d.isLocallyConstant_integrand f.2 x₀) (QuotientGroup.mk 1) M (N := Nat.card Z)
    Nat.card_pos ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨s, rfl⟩
    exact d.isLocallyConstant_gamma s
  · rintro _ ⟨s, rfl⟩ q
    exact d.gamma_pow s q
  · rintro _ ⟨s, rfl⟩
    exact d.gamma_mk_one s
  · intro q hq
    rw [d.eq_one_of_forall_gamma_eq_one fun s => hq _ ⟨s, rfl⟩]
  · rintro _ ⟨s, rfl⟩
    have h2 := hF (⟨s, d.S_le s.2⟩ * x₀)
    unfold kpTorusAverage at h2
    have h3 : (fun q => kpTorusAverageIntegrand T H S d.H_le χ' f (⟨s, d.S_le s.2⟩ * x₀) q) =
        fun q => (χ₀ s : ℂ) * (d.gamma s q * kpTorusAverageIntegrand T H S d.H_le χ' f x₀ q) := by
      funext q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      rw [d.integrand_mul_S hfS s x₀ h, d.gamma_mk]
    rw [h3, integral_const_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Units.ne_zero _)

/-- The abstract Stone–von Neumann comparison: the average is a linear isomorphism, commuting
with right translations, from the functions induced from `χ₀` onto the functions induced from
`χ'`, and both representations of `T` are irreducible. -/
theorem stoneVonNeumann :
    (∀ f ∈ kpTorusInducedFunctions p T S d.S_le χ₀, ∀ x : T,
      Integrable (kpTorusAverageIntegrand T H S d.H_le χ' f x) μ) ∧
    ∃ e : kpTorusInducedFunctions p T S d.S_le χ₀ ≃ₗ[ℂ] kpTorusInducedFunctions p T H d.H_le χ',
      (∀ f, ((e f : kpTorusInducedFunctions p T H d.H_le χ') : T → ℂ) =
        kpTorusAverage T H S d.H_le χ' μ f) ∧
      (∀ (y : T) f, e (kpTorusInducedRepresentation p T S d.S_le χ₀ y f) =
        kpTorusInducedRepresentation p T H d.H_le χ' y (e f)) ∧
      (kpTorusInducedRepresentation p T S d.S_le χ₀).IsIrreducible ∧
      (kpTorusInducedRepresentation p T H d.H_le χ').IsIrreducible := by
  refine ⟨fun f hf x => d.integrable_integrand μ hf x, ?_⟩
  have hsurj : Function.Surjective (d.averageMap μ) := by
    let W : Subrepresentation (kpTorusInducedRepresentation p T H d.H_le χ') :=
      { toSubmodule := LinearMap.range (d.averageMap μ)
        apply_mem_toSubmodule := by
          intro y φ hφ
          obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hφ
          exact LinearMap.mem_range.mpr ⟨_, d.averageMap_comm μ y f⟩ }
    have he0 : (⟨kpTorusSHFunction χ₀ χ', d.sh_mem⟩ :
        kpTorusInducedFunctions p T S d.S_le χ₀) ≠ 0 := by
      intro h
      have := congrFun (congrArg Subtype.val h) 1
      simp [d.sh_one] at this
    have hF0 : d.averageMap μ ⟨_, d.sh_mem⟩ ≠ 0 := fun h =>
      he0 ((map_eq_zero_iff _ (d.averageMap_injective μ)).mp h)
    have hW : W = ⊤ := d.eq_top_of_deltaInduced_mem W
      (d.deltaInduced_mem_of_ne_zero W _ (LinearMap.mem_range_self _ _) hF0)
    intro φ
    have : φ ∈ W.toSubmodule := by
      rw [hW]
      exact Submodule.mem_top
    exact LinearMap.mem_range.mp this
  have hbij : Function.Bijective (d.averageMap μ) := ⟨d.averageMap_injective μ, hsurj⟩
  refine ⟨LinearEquiv.ofBijective (d.averageMap μ) hbij, fun f => ?_, fun y f => ?_, ?_,
    d.isIrreducible_H⟩
  · rw [LinearEquiv.ofBijective_apply]
    rfl
  · simp only [LinearEquiv.ofBijective_apply]
    exact d.averageMap_comm μ y f
  · exact isIrreducible_of_linearEquiv
      (LinearEquiv.ofBijective (d.averageMap μ) hbij)
      (fun y f => by
        simp only [LinearEquiv.ofBijective_apply]
        exact d.averageMap_comm μ y f) d.isIrreducible_H

end Measure

end TopologicalGroup

end Average

end IsKPTorusStoneVonNeumannDatum

end Abstract

end Langlands.KazhdanPatterson
