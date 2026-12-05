import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth Čech cochains of an open cover and the partition-of-unity homotopy

For a family of sets `U : S → Set X` and a tuple of indices `τ : Fin m → S`, `cechInter U τ` is
the common part `U (τ 0) ∩ ⋯ ∩ U (τ (m - 1))`. Cochains on all tuples of indices, with values in
an additive group, carry the alternating face differential `cechTupleDifferential`, which
squares to zero. A cochain whose value on a tuple is a function on `E` is considered on the
common part of the tuple only; on the tuples whose sets have a common point this is the ordered
Čech complex of the cover.

For an open cover of an open subset of a finite-dimensional real normed space,
`nonempty_smoothCoverPartition` provides a smooth partition of unity on the union subordinate
to the cover, indexed by the cover itself (`SmoothCoverPartition`). The associated homotopy
`(K a)(τ) = ∑ₜ φₜ • a(t, τ)` contracts the Čech complex of smooth functions: a smooth cocycle of
positive degree is the differential of the smooth cochain `K a`
(`SmoothCoverPartition.cechTupleDifferential_homotopy`), and a smooth `0`-cocycle is the
restriction of the smooth function `∑ₜ φₜ • a(t)` on the union
(`SmoothCoverPartition.glue_eqOn`). This is the exactness of the rows of the Čech–de Rham
double complex of the cover, the classical partition-of-unity argument. See
`SmoothCechComplex.md`. -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Analysis

universe u v w

/-! ## Tuples of indices and their common parts -/

section Tuples

variable {X : Type u} {S : Type v}

/-- The common part `U (τ 0) ∩ ⋯ ∩ U (τ (m - 1))` of the sets indexed by a tuple. -/
def cechInter (U : S → Set X) {m : ℕ} (τ : Fin m → S) : Set X :=
  ⋂ i, U (τ i)

theorem mem_cechInter {U : S → Set X} {m : ℕ} {τ : Fin m → S} {x : X} :
    x ∈ cechInter U τ ↔ ∀ i, x ∈ U (τ i) :=
  mem_iInter

/-- The common part of a tuple lies in the common part of each of its faces. -/
theorem cechInter_subset_face (U : S → Set X) {n : ℕ} (τ : Fin (n + 1) → S) (j : Fin (n + 1)) :
    cechInter U τ ⊆ cechInter U (fun i => τ (j.succAbove i)) :=
  fun _ hx => mem_cechInter.2 fun i => mem_cechInter.1 hx (j.succAbove i)

theorem mem_cechInter_cons {U : S → Set X} {n : ℕ} {t : S} {τ : Fin n → S} {x : X} :
    x ∈ cechInter U (Fin.cons t τ : Fin (n + 1) → S) ↔ x ∈ U t ∧ x ∈ cechInter U τ := by
  simp only [mem_cechInter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

theorem cechInter_const_one (U : S → Set X) (t : S) :
    cechInter U (fun _ : Fin 1 => t) = U t := by
  ext x
  simp [mem_cechInter]

theorem cechInter_subset_iUnion (U : S → Set X) {n : ℕ} (τ : Fin (n + 1) → S) :
    cechInter U τ ⊆ ⋃ s, U s :=
  fun _ hx => mem_iUnion.2 ⟨τ 0, mem_cechInter.1 hx 0⟩

theorem isOpen_cechInter [TopologicalSpace X] {U : S → Set X} (hU : ∀ s, IsOpen (U s)) {m : ℕ}
    (τ : Fin m → S) : IsOpen (cechInter U τ) :=
  isOpen_iInter_of_finite fun i => hU (τ i)

theorem convex_cechInter {E : Type u} [AddCommGroup E] [Module ℝ E] {U : S → Set E}
    (hc : ∀ s, Convex ℝ (U s)) {m : ℕ} (τ : Fin m → S) : Convex ℝ (cechInter U τ) :=
  convex_iInter fun i => hc (τ i)

/-- The alternating face differential on cochains defined on all tuples of indices:
`(δ a)(s₀, …, s_{n+1}) = ∑ⱼ (-1)ʲ a(s₀, …, ŝ_j, …, s_{n+1})`. -/
def cechTupleDifferential (G : Type w) [AddCommGroup G] {n : ℕ} (a : (Fin (n + 1) → S) → G) :
    (Fin (n + 2) → S) → G :=
  fun τ => ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • a (fun i => τ (j.succAbove i))

theorem cechTupleDifferential_apply_apply {E : Type u} {G : Type w} [AddCommGroup G] {n : ℕ}
    (a : (Fin (n + 1) → S) → E → G) (τ : Fin (n + 2) → S) (x : E) :
    cechTupleDifferential (E → G) a τ x =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • a (fun i => τ (j.succAbove i)) x := by
  simp only [cechTupleDifferential, Finset.sum_apply, Pi.smul_apply]

theorem cechTupleDifferential_sub {G : Type w} [AddCommGroup G] {n : ℕ}
    (a b : (Fin (n + 1) → S) → G) :
    cechTupleDifferential G (a - b) = cechTupleDifferential G a - cechTupleDifferential G b := by
  funext τ
  simp only [cechTupleDifferential, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

private theorem succAbove_succAbove_of_le {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (k : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  rw [Fin.mk_le_mk] at h
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The face differential on tuples squares to zero. -/
theorem cechTupleDifferential_cechTupleDifferential (G : Type w) [AddCommGroup G] {n : ℕ}
    (a : (Fin (n + 1) → S) → G) :
    cechTupleDifferential G (cechTupleDifferential G a) = 0 := by
  funext τ
  simp only [cechTupleDifferential, Finset.smul_sum, Pi.zero_apply]
  rw [← Finset.sum_product']
  let P := Fin (n + 3) × Fin (n + 2)
  let T : Finset P := {x : P | (x.1 : ℕ) ≤ (x.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ x : P, x ∈ T → P := fun x hx =>
    (x.2.succ, Fin.castLT x.1 (lt_of_le_of_lt (Finset.mem_filter.mp hx).2 x.2.is_lt))
  apply Finset.sum_bij φ
  · intro x hx
    simp only [T, φ, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT, not_le] at hx ⊢
    omega
  · intro x hx y hy h
    have h1 : x.2.succ = y.2.succ := congrArg Prod.fst h
    have h2 : (x.1 : ℕ) = y.1 := congrArg (fun z : P => (z.2 : ℕ)) h
    exact Prod.ext (Fin.ext h2) (Fin.succ_injective _ h1)
  · rintro ⟨a1, b'⟩ hx
    simp only [T, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hx
    have ha : a1 ≠ 0 := by
      rintro rfl
      simp at hx
    refine ⟨(Fin.castSucc b', a1.pred ha), ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · simp only [φ, Fin.succ_pred, Fin.castLT_castSucc]
  · rintro ⟨b, c⟩ hx
    have hbc : (b : ℕ) ≤ c := (Finset.mem_filter.mp hx).2
    let b' : Fin (n + 2) := Fin.castLT b (lt_of_le_of_lt hbc c.is_lt)
    have hb : b'.castSucc = b := Fin.castSucc_castLT _ _
    have hle : b' ≤ c := by
      rw [Fin.le_def]
      exact hbc
    have hface : (fun k => τ (c.succ.succAbove (b'.succAbove k))) =
        fun k => τ (b.succAbove (c.succAbove k)) := by
      funext k
      rw [succAbove_succAbove_of_le hle k, hb]
    change (-1 : ℤ) ^ (b : ℕ) • (-1 : ℤ) ^ (c : ℕ) • a (fun k => τ (b.succAbove (c.succAbove k))) =
      -((-1 : ℤ) ^ (c.succ : ℕ) • (-1 : ℤ) ^ (b' : ℕ) •
        a (fun k => τ (c.succ.succAbove (b'.succAbove k))))
    rw [hface, smul_smul, smul_smul, ← neg_smul]
    congr 1
    simp only [b', Fin.val_castLT, Fin.val_succ, pow_succ]
    ring

/-- The face of `(t, τ)` that omits vertex `j + 1` is `t` followed by the `j`-th face of `τ`. -/
theorem cons_succAbove_succ {n : ℕ} (t : S) (τ : Fin (n + 1) → S) (j : Fin (n + 1)) :
    (fun l => (Fin.cons t τ : Fin (n + 2) → S) (j.succ.succAbove l)) =
      (Fin.cons t (fun i => τ (j.succAbove i)) : Fin (n + 1) → S) := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp
  · simp [Fin.succ_succAbove_succ]

/-- The face of `(t, τ)` that omits vertex `0` is `τ`. -/
theorem cons_succAbove_zero {n : ℕ} (t : S) (τ : Fin (n + 1) → S) :
    (fun l => (Fin.cons t τ : Fin (n + 2) → S) ((0 : Fin (n + 2)).succAbove l)) = τ := by
  funext l
  simp

/-- Expansion of the differential at a tuple `(t, τ)` along its first vertex. -/
theorem cechTupleDifferential_cons {G : Type w} [AddCommGroup G] {n : ℕ}
    (a : (Fin (n + 1) → S) → G) (t : S) (τ : Fin (n + 1) → S) :
    cechTupleDifferential G a (Fin.cons t τ) =
      a τ - ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        a (Fin.cons t (fun i => τ (j.succAbove i))) := by
  rw [cechTupleDifferential, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [cons_succAbove_zero]
  congr 2
  funext j
  rw [cons_succAbove_succ]

/-- Expansion of the differential of a `0`-cochain at a pair `(t, s)`. -/
theorem cechTupleDifferential_cons_one {G : Type w} [AddCommGroup G]
    (a : (Fin 1 → S) → G) (t : S) (τ : Fin 1 → S) :
    cechTupleDifferential G a (Fin.cons t τ) = a τ - a (fun _ => t) := by
  rw [cechTupleDifferential, Fin.sum_univ_two]
  have h0 : (fun i : Fin 1 => (Fin.cons t τ : Fin 2 → S) ((0 : Fin 2).succAbove i)) = τ := by
    funext i
    simp
  have h1 : (fun i : Fin 1 => (Fin.cons t τ : Fin 2 → S) ((1 : Fin 2).succAbove i)) =
      fun _ => t := by
    funext i
    fin_cases i
    rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

end Tuples

/-! ## A smooth partition of unity indexed by the cover -/

section Partition

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type v}

/-- A smooth partition of unity on the union `⋃ s, U s`, indexed by the cover itself and
subordinate to it: each function is smooth at every point of the union and vanishes near every
point of the union outside its own set, the family is locally finite on the union, and it sums
to `1` there. The functions are only relevant on the union. -/
structure SmoothCoverPartition (U : S → Set E) where
  /-- The functions of the partition. -/
  toFun : S → E → ℝ
  contDiffAt : ∀ t, ∀ x ∈ ⋃ s, U s, ContDiffAt ℝ ∞ (toFun t) x
  eventuallyEq_zero : ∀ t, ∀ x ∈ ⋃ s, U s, x ∉ U t → toFun t =ᶠ[𝓝 x] 0
  locallyFinite : ∀ x ∈ ⋃ s, U s, ∃ N ∈ 𝓝 x, {t | ∃ y ∈ N, toFun t y ≠ 0}.Finite
  sum_eq_one : ∀ x ∈ ⋃ s, U s, ∑ᶠ t, toFun t x = 1

/-- An open cover of an open subset of a finite-dimensional real normed space has a smooth
partition of unity on its union subordinate to it (Mathlib's
`SmoothPartitionOfUnity.exists_isSubordinate` on the open subset as a manifold, extended by
zero). -/
theorem nonempty_smoothCoverPartition [FiniteDimensional ℝ E] {U : S → Set E}
    (hU : ∀ s, IsOpen (U s)) : Nonempty (SmoothCoverPartition U) := by
  classical
  let X : TopologicalSpace.Opens E := ⟨⋃ s, U s, isOpen_iUnion hU⟩
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have : SigmaCompactSpace X := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (s := (univ : Set X)) isClosed_univ (fun t => ((↑) : X → E) ⁻¹' U t)
    (fun t => (hU t).preimage continuous_subtype_val)
    (fun x _ => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 (show (x : E) ∈ ⋃ s, U s from x.2)
      exact mem_iUnion.2 ⟨s, hs⟩)
  let φ : S → E → ℝ := fun t y => if h : y ∈ ⋃ s, U s then f t ⟨y, h⟩ else 0
  have hφ : ∀ t (y : X), φ t y = f t y := fun t y => by
    have hy : (y : E) ∈ ⋃ s, U s := y.2
    show (if h : (y : E) ∈ ⋃ s, U s then f t ⟨y, h⟩ else 0) = f t y
    rw [dite_eq_left hy]
  have hemb : Topology.IsOpenEmbedding ((↑) : X → E) := X.isOpen.isOpenEmbedding_subtypeVal
  refine ⟨⟨φ, ?_, ?_, ?_, ?_⟩⟩
  · intro t x hx
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y : X => φ t y) ⟨x, hx⟩ := by
      have : (fun y : X => φ t y) = f t := funext (hφ t)
      rw [this]
      exact (f t).contMDiff.contMDiffAt
    exact contMDiffAt_subtype_iff.1 h1
  · intro t x hx hxt
    have hnot : (⟨x, hx⟩ : X) ∉ tsupport (f t) := fun h => hxt (hf t h)
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have hmap : Filter.map ((↑) : X → E) (𝓝 (⟨x, hx⟩ : X)) = 𝓝 x := hemb.map_nhds_eq ⟨x, hx⟩
    rw [Filter.EventuallyEq, ← hmap, Filter.eventually_map]
    filter_upwards [hnot] with y hy
    rw [hφ t y]
    exact hy
  · intro x hx
    obtain ⟨N', hN', hfin⟩ := f.locallyFinite ⟨x, hx⟩
    refine ⟨((↑) : X → E) '' N', ?_, hfin.subset ?_⟩
    · rw [← hemb.map_nhds_eq ⟨x, hx⟩]
      exact image_mem_map hN'
    · rintro t ⟨_, ⟨z, hz, rfl⟩, hne⟩
      rw [hφ t z] at hne
      exact ⟨z, hne, hz⟩
  · intro x hx
    rw [show (fun t => φ t x) = fun t => f t ⟨x, hx⟩ from funext fun t => hφ t ⟨x, hx⟩]
    exact f.sum_eq_one (mem_univ _)

namespace SmoothCoverPartition

variable {U : S → Set E} (P : SmoothCoverPartition U)

theorem eq_zero_of_notMem {t : S} {x : E} (hx : x ∈ ⋃ s, U s) (hxt : x ∉ U t) :
    P.toFun t x = 0 :=
  (P.eventuallyEq_zero t x hx hxt).self_of_nhds

theorem finite_support {x : E} (hx : x ∈ ⋃ s, U s) : {t | P.toFun t x ≠ 0}.Finite := by
  obtain ⟨N, hN, hfin⟩ := P.locallyFinite x hx
  exact hfin.subset fun t ht => ⟨x, mem_of_mem_nhds hN, ht⟩

/-- At a point of the union, a finsum against the partition is a finite sum over the indices
where the partition does not vanish, and these coefficients sum to `1`. -/
theorem finsum_smul_eq_sum {G : Type w} [AddCommGroup G] [Module ℝ G] {x : E}
    (hx : x ∈ ⋃ s, U s) (g : S → G) :
    ∑ᶠ t, P.toFun t x • g t = ∑ t ∈ (P.finite_support hx).toFinset, P.toFun t x • g t := by
  apply finsum_eq_sum_of_support_subset
  intro t ht
  rw [Set.Finite.coe_toFinset]
  intro h0
  exact (Function.mem_support.1 ht) (by rw [h0, zero_smul])

theorem sum_toFun_eq_one {x : E} (hx : x ∈ ⋃ s, U s) :
    ∑ t ∈ (P.finite_support hx).toFinset, P.toFun t x = 1 := by
  rw [← P.sum_eq_one x hx]
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro t ht
  rw [Set.Finite.coe_toFinset]
  exact Function.mem_support.1 ht

/-- A locally finite combination `∑ₜ φₜ • gₜ` is smooth at a point of the union where each
`gₜ` whose set contains the point is smooth. -/
theorem contDiffAt_finsum_smul {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : S → E → G} {x : E} (hx : x ∈ ⋃ s, U s)
    (hg : ∀ t, x ∈ U t → ContDiffAt ℝ ∞ (g t) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ᶠ t, P.toFun t y • g t y) x := by
  obtain ⟨N, hN, hfin⟩ := P.locallyFinite x hx
  have heq : (fun y => ∑ᶠ t, P.toFun t y • g t y) =ᶠ[𝓝 x]
      fun y => ∑ t ∈ hfin.toFinset, P.toFun t y • g t y := by
    filter_upwards [hN] with y hy
    apply finsum_eq_sum_of_support_subset
    intro t ht
    rw [Set.Finite.coe_toFinset]
    refine ⟨y, hy, fun h0 => (Function.mem_support.1 ht) ?_⟩
    rw [h0, zero_smul]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  refine ContDiffAt.sum fun t _ => ?_
  by_cases hxt : x ∈ U t
  · exact (P.contDiffAt t x hx).smul (hg t hxt)
  · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [P.eventuallyEq_zero t x hx hxt] with y hy
    rw [hy, Pi.zero_apply, zero_smul]

/-! ### The homotopy of the Čech complex of smooth functions -/

variable {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The partition-of-unity homotopy `(K a)(τ) = ∑ₜ φₜ • a(t, τ)` on cochains of functions. -/
def homotopy {n : ℕ} (a : (Fin (n + 2) → S) → E → G) : (Fin (n + 1) → S) → E → G :=
  fun τ x => ∑ᶠ t, P.toFun t x • a (Fin.cons t τ) x

/-- The function `∑ₜ φₜ • a(t)` glued from a `0`-cochain of functions. -/
def glue (a : (Fin 1 → S) → E → G) : E → G :=
  fun x => ∑ᶠ t, P.toFun t x • a (fun _ => t) x

theorem contDiffOn_homotopy (hU : ∀ s, IsOpen (U s)) {n : ℕ} {a : (Fin (n + 2) → S) → E → G}
    (ha : ∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ)) (τ : Fin (n + 1) → S) :
    ContDiffOn ℝ ∞ (P.homotopy a τ) (cechInter U τ) := by
  intro x hx
  refine (P.contDiffAt_finsum_smul (cechInter_subset_iUnion U τ hx) fun t ht => ?_)
    |>.contDiffWithinAt
  have hmem : x ∈ cechInter U (Fin.cons t τ : Fin (n + 2) → S) := mem_cechInter_cons.2 ⟨ht, hx⟩
  exact (ha _).contDiffAt ((isOpen_cechInter hU _).mem_nhds hmem)

theorem contDiffOn_glue (hU : ∀ s, IsOpen (U s)) {a : (Fin 1 → S) → E → G}
    (ha : ∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ)) :
    ContDiffOn ℝ ∞ (P.glue a) (⋃ s, U s) := by
  intro x hx
  refine (P.contDiffAt_finsum_smul hx fun t ht => ?_).contDiffWithinAt
  have hmem : x ∈ cechInter U (fun _ : Fin 1 => t) := by
    rw [cechInter_const_one]
    exact ht
  exact (ha _).contDiffAt ((isOpen_cechInter hU _).mem_nhds hmem)

/-- Row exactness in positive degrees: if a cochain `a` of functions is a cocycle on the
common parts, then the differential of `K a` agrees with `a` on the common parts. -/
theorem cechTupleDifferential_homotopy {n : ℕ} {a : (Fin (n + 2) → S) → E → G}
    (hδ : ∀ τ, EqOn (cechTupleDifferential (E → G) a τ) 0 (cechInter U τ))
    (τ : Fin (n + 2) → S) :
    EqOn (cechTupleDifferential (E → G) (P.homotopy a) τ) (a τ) (cechInter U τ) := by
  intro x hx
  have hX : x ∈ ⋃ s, U s := cechInter_subset_iUnion U τ hx
  -- the cocycle identity at `(t, τ)`, multiplied by `φₜ x`
  have key : ∀ t, P.toFun t x • a τ x = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
      (P.toFun t x • a (Fin.cons t (fun i => τ (j.succAbove i))) x) := by
    intro t
    by_cases ht : x ∈ U t
    · have hmem : x ∈ cechInter U (Fin.cons t τ : Fin (n + 3) → S) :=
        mem_cechInter_cons.2 ⟨ht, hx⟩
      have h0 := hδ _ hmem
      rw [cechTupleDifferential_cons, Pi.zero_apply, Pi.sub_apply, sub_eq_zero,
        Finset.sum_apply] at h0
      rw [h0, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_comm]
    · rw [P.eq_zero_of_notMem hX ht]
      simp
  rw [cechTupleDifferential_apply_apply]
  simp only [homotopy]
  simp_rw [P.finsum_smul_eq_sum hX]
  rw [← one_smul ℝ (a τ x), ← P.sum_toFun_eq_one hX, Finset.sum_smul]
  simp_rw [key, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Row exactness in degree `0`: a `0`-cocycle of functions agrees on each set of the cover
with the glued function. -/
theorem glue_eqOn {a : (Fin 1 → S) → E → G}
    (hδ : ∀ τ, EqOn (cechTupleDifferential (E → G) a τ) 0 (cechInter U τ))
    (τ : Fin 1 → S) : EqOn (P.glue a) (a τ) (cechInter U τ) := by
  intro x hx
  have hX : x ∈ ⋃ s, U s := cechInter_subset_iUnion U τ hx
  have key : ∀ t, P.toFun t x • a (fun _ => t) x = P.toFun t x • a τ x := by
    intro t
    by_cases ht : x ∈ U t
    · have hmem : x ∈ cechInter U (Fin.cons t τ : Fin 2 → S) := mem_cechInter_cons.2 ⟨ht, hx⟩
      have h0 := hδ _ hmem
      rw [cechTupleDifferential_cons_one, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at h0
      rw [h0]
    · rw [P.eq_zero_of_notMem hX ht, zero_smul, zero_smul]
  simp only [glue]
  rw [finsum_congr key, P.finsum_smul_eq_sum hX, ← Finset.sum_smul, P.sum_toFun_eq_one hX,
    one_smul]

end SmoothCoverPartition

end Partition

end Langlands.Analysis
