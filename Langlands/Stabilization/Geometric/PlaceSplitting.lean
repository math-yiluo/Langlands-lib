import Langlands.Stabilization.Geometric.SplittingFactors

/-! # Iteration of binary splitting over places -/

noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
open Langlands.GMFamily

namespace Langlands.Stabilization.Geometric

variable {ι : Type*}

/-- Select one weighted factor and take the ordinary factors at the other places. -/
def placeExpansion (s : Finset ι) (D b : ι → ℂ) : ℂ :=
  ∑ i ∈ s, D i * ∏ j ∈ s.erase i, b j

theorem placeExpansion_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (D b : ι → ℂ) :
    placeExpansion (insert i s) D b = D i * (∏ j ∈ s, b j) + b i * placeExpansion s D b := by
  unfold placeExpansion
  rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := by rintro rfl; contradiction
  rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (fun h => hi (Finset.mem_erase.mp h).2)]
  ring

/-- Keep `o` in the remainder, so it can be chosen archimedean. The condition
`P` need only persist on deleting a place whose ordinary factor is nonzero. -/
theorem placeExpansion_of_binary (o : ι) (P : Finset ι → Prop) (A : Finset ι → ℂ) (b : ι → ℂ)
    (keep : ∀ i s, i ∉ s → o ∈ s → P (insert i s) → b i ≠ 0 → P s)
    (split : ∀ i s, i ∉ s → o ∈ s → P (insert i s) →
      A (insert i s) = A {i} * (∏ j ∈ s, b j) + b i * A s)
    (S : Finset ι) (ho : o ∈ S) (hP : P S) :
    A S = placeExpansion S (fun i => A {i}) b := by
  suffices h : ∀ t : Finset ι, o ∉ t → P (insert o t) →
      A (insert o t) = placeExpansion (insert o t) (fun i => A {i}) b by
    simpa only [Finset.insert_erase ho] using h (S.erase o) (Finset.notMem_erase _ _)
      (by rwa [Finset.insert_erase ho])
  intro t
  induction t using Finset.induction_on with
  | empty => simp [placeExpansion]
  | @insert i t hi ih =>
    intro hot hp
    have hne : o ≠ i := fun h => hot (Finset.mem_insert.mpr (.inl h))
    have hn : i ∉ insert o t := by simp [hne.symm, hi]
    have ht : o ∉ t := fun h => hot (Finset.mem_insert_of_mem h)
    rw [Finset.insert_comm] at hp ⊢
    rw [split i _ hn (Finset.mem_insert_self _ _) hp, placeExpansion_insert hn]
    by_cases hz : b i = 0
    · simp [hz]
    rw [ih ht (keep i _ hn (Finset.mem_insert_self _ _) hp hz)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Block values at every ambient Levi. The unweighted value at `a` is a product. -/
structure SplittingTable (ι : Type*) (a : Submodule ℝ E) where
  value : Finset ι → Submodule ℝ E → ℂ
  ordinary : ι → ℂ
  at_self : ∀ s : Finset ι, s.Nonempty → value s a = ∏ j ∈ s, ordinary j

namespace SplittingTable

variable (T U : SplittingTable ι a) (o : ι)

/-- The binary formulas (4.6) or (6.2) on singleton splits retaining `o`. -/
def Splits (R : Finset E) : Prop :=
  ∀ i s, i ∉ s → o ∈ s → T.value (insert i s) (centralSpace R) =
    geometricSplit R a (fun L K => T.value {i} L * T.value s K)

/-- The principal stable formula (6.3), including its quotient orders. -/
def SplitsStable (R : Finset E) (n : Submodule ℝ E → Submodule ℝ E → ℕ) : Prop :=
  ∀ i s, i ∉ s → o ∈ s → T.value (insert i s) (centralSpace R) =
    geometricSplit R a (fun L K => (n L K : ℂ)⁻¹ * T.value {i} L * T.value s K)

variable (hR : IsRootSet R) (ha : IsLeviSpace R a) (hp : a ≠ centralSpace R)

include hR ha hp in
theorem difference (hT : T.Splits o R) (hU : U.Splits o R)
    (hproper : ∀ s : Finset ι, s.Nonempty → ∀ L ∈ leviSpaces R a, L ≠ centralSpace R →
      U.value s L = T.value s L) (S : Finset ι) (ho : o ∈ S) :
    U.value S (centralSpace R) - T.value S (centralSpace R) =
      placeExpansion S (fun i => U.value {i} (centralSpace R) - T.value {i} (centralSpace R))
        T.ordinary := by
  refine placeExpansion_of_binary o (fun _ => True)
    (fun s => U.value s (centralSpace R) - T.value s (centralSpace R)) T.ordinary
    (by intros; trivial) ?_ S ho trivial
  intro i s hi hs _
  rw [hU i s hi hs, hT i s hi hs, geometricSplit_sub hR ha hp _ _ _ _
    (hproper {i} (Finset.singleton_nonempty i)) (hproper s ⟨o, hs⟩),
    T.at_self s ⟨o, hs⟩, T.at_self {i} (Finset.singleton_nonempty i), Finset.prod_singleton]

include hR ha hp in
theorem principal (n : Submodule ℝ E → Submodule ℝ E → ℕ) (hT : T.SplitsStable o R n)
    (hl : n (centralSpace R) a = 1) (hr : n a (centralSpace R) = 1)
    (u : ι) (hproper : ∀ s : Finset ι, u ∈ s → ∀ L ∈ leviSpaces R a, L ≠ centralSpace R →
      T.value s L = 0) (S : Finset ι) (ho : o ∈ S) (hu : u ∈ S) :
    T.value S (centralSpace R) =
      placeExpansion S (fun i => T.value {i} (centralSpace R)) T.ordinary := by
  refine placeExpansion_of_binary o (fun s => u ∈ s) (fun s => T.value s (centralSpace R))
    T.ordinary ?_ ?_ S ho hu
  · intro i s _ _ hui hn
    rcases Finset.mem_insert.mp hui with h | h
    · subst i
      have hz := hproper {u} (Finset.mem_singleton_self _) a (self_mem_leviSpaces hR ha) hp
      rw [T.at_self {u} (Finset.singleton_nonempty u), Finset.prod_singleton] at hz
      exact (hn hz).elim
    exact h
  · intro i s hi hs hui
    rw [hT i s hi hs, geometricSplit_stable hR ha hp _ _ n hl hr,
      T.at_self s ⟨o, hs⟩, T.at_self {i} (Finset.singleton_nonempty i), Finset.prod_singleton]
    rcases Finset.mem_insert.mp hui with h | h
    · exact .inl (hproper {i} (Finset.mem_singleton.mpr h))
    exact .inr (hproper s h)

end SplittingTable

/-- Iterating the auxiliary stable formula (6.3′) needs no unstable factor. -/
theorem auxiliary_placeExpansion (o : ι) (A : Finset ι → ℂ) (b : ι → ℂ)
    (split : ∀ i s, i ∉ s → o ∈ s →
      A (insert i s) = b i * A s + A {i} * ∏ j ∈ s, b j)
    (S : Finset ι) (ho : o ∈ S) :
    A S = placeExpansion S (fun i => A {i}) b := by
  refine placeExpansion_of_binary o (fun _ => True) A b (by intros; trivial) ?_ S ho trivial
  intro i s hi hs _
  rw [split i s hi hs, add_comm]

end Langlands.Stabilization.Geometric
