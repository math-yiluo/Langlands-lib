import Langlands.Global.GeneralLinearResidualBlockSwapSelfPairResidue

/-! # Continuation of linear functionals of a finite-dimensional family from separating values

Let `f : ℂ → W` take values in a finite-dimensional complex vector space `W`, and let `e x`, for
`x` in a set `X`, be linear functionals on `W` that separate the points of `W`. In the
application `W` is a finite-dimensional space of automorphic forms containing the values of an
intertwining operator on the line `z λ₁` (Bernstein–Lapid, Theorem 2.3 (3), in the Library as
`IntertwiningMeromorphicContinuationStatement`), and `e x` is evaluation at the adelic point `x`.

Every linear functional on `W` is a finite linear combination of the `e x`
(`exists_sum_eq_of_separating`). Hence if every scalar function `z ↦ e x (f z)` continues from
a right half-plane to a meromorphic function on `ℂ` with the pole profile
`HasRightHalfPlanePoleProfile` for one condition `cond`, then so does `z ↦ ℓ (f z)` for every
linear functional `ℓ` on `W` (`HasContinuationWithPoleProfile.of_separating`), for example a
pairing over a Levi quotient. The same holds for residues: if the residue of the continuation of
`z ↦ e x (f z)` at `z₀` is `e x ρ` for a fixed `ρ ∈ W`, then the residue of the continuation of
`z ↦ ℓ (f z)` at `z₀` is `ℓ ρ` (`HasContinuationWithResidue.of_separating`). -/

noncomputable section

open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

/-- **Meromorphic continuation with the right half-plane pole profile.** The function `f`
agrees on some right half-plane `σ < Re z` with a function `M`, meromorphic on `ℂ`, that is
holomorphic on `0 ≤ Re z` off `z = 1` and has at most a simple pole at `1`, which only occurs
when `cond` holds (`HasRightHalfPlanePoleProfile M cond`). By the identity theorem `M` is
determined by `f` up to its values on a discrete set, so this is a property of the germ of `f`
at the right end of the real axis. -/
def HasContinuationWithPoleProfile (f : ℂ → ℂ) (cond : Prop) : Prop :=
  ∃ (σ : ℝ) (M : ℂ → ℂ), Meromorphic M ∧ (∀ z : ℂ, σ < z.re → M z = f z) ∧
    HasRightHalfPlanePoleProfile M cond

/-- **Meromorphic continuation with a given residue.** The function `f` agrees on some right
half-plane `σ < Re z` with a function `M`, meromorphic on `ℂ`, such that `(z - z₀) M(z) → w` as
`z → z₀` (`HasResidueAt M z₀ w`). -/
def HasContinuationWithResidue (f : ℂ → ℂ) (z₀ w : ℂ) : Prop :=
  ∃ (σ : ℝ) (M : ℂ → ℂ), Meromorphic M ∧ (∀ z : ℂ, σ < z.re → M z = f z) ∧ HasResidueAt M z₀ w

/-- **Separating functionals span the dual.** If the linear functionals `e x` on a
finite-dimensional vector space `W` separate its points, then every linear functional on `W` is a
finite linear combination of them. -/
theorem exists_sum_eq_of_separating {K W X : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (e : X → Module.Dual K W)
    (hsep : ∀ w : W, (∀ x, e x w = 0) → w = 0) (ℓ : Module.Dual K W) :
    ∃ (m : ℕ) (x : Fin m → X) (a : Fin m → K), ℓ = ∑ j, a j • e (x j) := by
  have hco : (Submodule.span K (Set.range e)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    exact (Submodule.mem_bot K).mpr (hsep w fun x => hw _ (Submodule.subset_span ⟨x, rfl⟩))
  have htop : Submodule.span K (Set.range e) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K (Set.range e)),
      hco, Submodule.dualAnnihilator_bot]
  have hℓ : ℓ ∈ Submodule.span K (Set.range e) := htop ▸ Submodule.mem_top
  obtain ⟨m, a, g, hg⟩ := Submodule.mem_span_set'.mp hℓ
  choose x hx using fun j => (g j).2
  refine ⟨m, x, a, ?_⟩
  rw [← hg]
  exact Finset.sum_congr rfl fun j _ => by rw [hx j]

/-- A lower bound for the orders of finitely many meromorphic functions at `x` bounds the order
of their sum. -/
theorem le_meromorphicOrderAt_sum {ι : Type*} (s : Finset ι) {M : ι → ℂ → ℂ} {x : ℂ}
    {n : WithTop ℤ} (hm : ∀ i ∈ s, MeromorphicAt (M i) x)
    (h : ∀ i ∈ s, n ≤ meromorphicOrderAt (M i) x) :
    n ≤ meromorphicOrderAt (fun z => ∑ i ∈ s, M i z) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [meromorphicOrderAt_const]
    simp
  | insert a s ha ih =>
    have hs : (fun z => ∑ i ∈ insert a s, M i z) = M a + fun z => ∑ i ∈ s, M i z := by
      funext z
      simp [Finset.sum_insert ha]
    rw [hs]
    have hma := hm a (Finset.mem_insert_self a s)
    have hms : MeromorphicAt (fun z => ∑ i ∈ s, M i z) x :=
      MeromorphicAt.fun_sum fun i hi => hm i (Finset.mem_insert_of_mem hi)
    exact (le_min (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))).trans (meromorphicOrderAt_add hma hms)

/-- Multiplication by a constant does not decrease the order. -/
theorem meromorphicOrderAt_le_const_mul {M : ℂ → ℂ} {x : ℂ} (a : ℂ) :
    meromorphicOrderAt M x ≤ meromorphicOrderAt (fun z => a * M z) x := by
  classical
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul]
    rw [meromorphicOrderAt_const]
    simp
  · have hfun : (fun z => a * M z) = a • M := by
      funext z
      simp [smul_eq_mul]
    rw [hfun, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt ha]

/-- The right half-plane pole profile is preserved by finite linear combinations of meromorphic
functions. -/
theorem HasRightHalfPlanePoleProfile.linearCombination {m : ℕ} {M : Fin m → ℂ → ℂ}
    {cond : Prop} (a : Fin m → ℂ) (hm : ∀ j, Meromorphic (M j))
    (h : ∀ j, HasRightHalfPlanePoleProfile (M j) cond) :
    HasRightHalfPlanePoleProfile (fun z => ∑ j, a j * M j z) cond := by
  have key : ∀ (x : ℂ) (n : WithTop ℤ), (∀ j, n ≤ meromorphicOrderAt (M j) x) →
      n ≤ meromorphicOrderAt (fun z => ∑ j, a j * M j z) x := fun x n hn =>
    le_meromorphicOrderAt_sum Finset.univ
      (fun j _ => (MeromorphicAt.const (a j) x).mul (hm j x))
      fun j _ => (hn j).trans (meromorphicOrderAt_le_const_mul (a j))
  refine ⟨fun z₀ hz hne => key z₀ 0 fun j => (h j).1 z₀ hz hne, key 1 (-1) fun j => (h j).2.1,
    fun hlt => ?_⟩
  by_contra hc
  exact (not_le.mpr hlt) (key 1 0 fun j => not_lt.mp fun hj => hc ((h j).2.2 hj))

/-- Residues of finitely many functions at `z₀` give the residue of a linear combination. -/
theorem HasResidueAt.linearCombination {m : ℕ} {M : Fin m → ℂ → ℂ} {z₀ : ℂ} {w : Fin m → ℂ}
    (a : Fin m → ℂ) (h : ∀ j, HasResidueAt (M j) z₀ (w j)) :
    HasResidueAt (fun z => ∑ j, a j * M j z) z₀ (∑ j, a j * w j) := by
  have hsum := tendsto_finsetSum Finset.univ fun j _ => (h j).const_mul (a j)
  refine hsum.congr fun z => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- For finitely many reals `σ j`, every `z` with `∑ j, |σ j| < Re z` lies in each half-plane
`σ j < Re z`. -/
theorem lt_re_of_sum_abs_lt {m : ℕ} (σ : Fin m → ℝ) {z : ℂ} (hz : ∑ j, |σ j| < z.re)
    (j : Fin m) : σ j < z.re :=
  lt_of_le_of_lt ((le_abs_self (σ j)).trans
    (Finset.single_le_sum (f := fun i => |σ i|) (fun i _ => abs_nonneg (σ i))
      (Finset.mem_univ j))) hz

/-- **Pole profile of every linear functional from separating values.** Let `f : ℂ → W` take
values in a finite-dimensional space `W` and let the functionals `e x` separate the points of
`W`. If every `z ↦ e x (f z)` has a meromorphic continuation with the right half-plane pole
profile for `cond`, then so has `z ↦ ℓ (f z)` for every linear functional `ℓ` on `W`. -/
theorem HasContinuationWithPoleProfile.of_separating {W X : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (e : X → Module.Dual ℂ W)
    (hsep : ∀ w : W, (∀ x, e x w = 0) → w = 0) {f : ℂ → W} {cond : Prop}
    (hx : ∀ x, HasContinuationWithPoleProfile (fun z => e x (f z)) cond)
    (ℓ : Module.Dual ℂ W) :
    HasContinuationWithPoleProfile (fun z => ℓ (f z)) cond := by
  obtain ⟨m, x, a, rfl⟩ := exists_sum_eq_of_separating e hsep ℓ
  choose σ M hMm hMeq hMp using fun j => hx (x j)
  have hmul : ∀ j, Meromorphic (fun z => a j * M j z) := fun j y =>
    (MeromorphicAt.const (a j) y).mul (hMm j y)
  refine ⟨∑ j, |σ j|, fun z => ∑ j, a j * M j z,
    fun y => MeromorphicAt.fun_sum fun j _ => hmul j y, fun z hz => ?_,
    HasRightHalfPlanePoleProfile.linearCombination a hMm hMp⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hMeq j z (lt_re_of_sum_abs_lt σ hz j)]

/-- **Residue of every linear functional from separating values.** Let `f : ℂ → W` take values
in a finite-dimensional space `W`, let the functionals `e x` separate the points of `W`, and let
`ρ ∈ W`. If every `z ↦ e x (f z)` has a meromorphic continuation with residue `e x ρ` at `z₀`,
then `z ↦ ℓ (f z)` has a meromorphic continuation with residue `ℓ ρ` at `z₀`, for every linear
functional `ℓ` on `W`. -/
theorem HasContinuationWithResidue.of_separating {W X : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (e : X → Module.Dual ℂ W)
    (hsep : ∀ w : W, (∀ x, e x w = 0) → w = 0) {f : ℂ → W} {z₀ : ℂ} (ρ : W)
    (hx : ∀ x, HasContinuationWithResidue (fun z => e x (f z)) z₀ (e x ρ))
    (ℓ : Module.Dual ℂ W) :
    HasContinuationWithResidue (fun z => ℓ (f z)) z₀ (ℓ ρ) := by
  obtain ⟨m, x, a, rfl⟩ := exists_sum_eq_of_separating e hsep ℓ
  choose σ M hMm hMeq hMr using fun j => hx (x j)
  have hmul : ∀ j, Meromorphic (fun z => a j * M j z) := fun j y =>
    (MeromorphicAt.const (a j) y).mul (hMm j y)
  refine ⟨∑ j, |σ j|, fun z => ∑ j, a j * M j z,
    fun y => MeromorphicAt.fun_sum fun j _ => hmul j y, fun z hz => ?_, ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hMeq j z (lt_re_of_sum_abs_lt σ hz j)]
  · have hres := HasResidueAt.linearCombination a hMr
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact hres

end Langlands.Global.CuspidalPairEisenstein
