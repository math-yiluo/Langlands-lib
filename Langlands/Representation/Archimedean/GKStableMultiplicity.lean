import Langlands.Representation.Archimedean.GKCompositionSeries

/-!
# Chain conditions from compact multiplicities

Let `ρ` and `π` act on `V`, and let `τ i` (`i` in a finite type) be matrix representations of
`K` whose spaces of `K`-intertwiners into `ρ` are finite-dimensional. For a subspace `W`, the
intertwiners with values in `W` form a subspace `GKStableSubspaces.multiplicitySpace W d τ` of
those spaces. If every strict inclusion `W < N` of stable subspaces is detected by an
intertwiner from some `τ i` with values in `N` but not in `W`, then the sum over `i` of the
dimensions of these subspaces is a strictly monotone function, bounded by its value at `⊤`,
from the stable subspaces to `ℕ`. Both chain conditions follow
(`GKStableSubspaces.wellFounded_of_exists_intertwiner`).

See `GKStableMultiplicity.md`.
-/

noncomputable section

open Module
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uι

namespace GKStableSubspaces

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}

variable (ρ) in
/-- The `K`-intertwiners from the matrix representation `τ` into `ρ` whose values lie in `W`,
as a subspace of all `K`-intertwiners `gkIntertwiners ρ d τ`. -/
def multiplicitySpace (W : Submodule ℂ V) (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ (gkIntertwiners ρ d τ) where
  carrier := {T | ∀ x, (T : (Fin d → ℂ) →ₗ[ℂ] V) x ∈ W}
  zero_mem' := fun x => by
    change (0 : (Fin d → ℂ) →ₗ[ℂ] V) x ∈ W
    rw [LinearMap.zero_apply]
    exact W.zero_mem
  add_mem' {S T} hS hT := fun x => by
    change ((S : (Fin d → ℂ) →ₗ[ℂ] V) + T) x ∈ W
    rw [LinearMap.add_apply]
    exact W.add_mem (hS x) (hT x)
  smul_mem' c T hT := fun x => by
    change (c • (T : (Fin d → ℂ) →ₗ[ℂ] V)) x ∈ W
    rw [LinearMap.smul_apply]
    exact W.smul_mem c (hT x)

theorem mem_multiplicitySpace {W : Submodule ℂ V} {d : ℕ} {τ : K →* Matrix (Fin d) (Fin d) ℂ}
    (T : gkIntertwiners ρ d τ) :
    T ∈ multiplicitySpace ρ W d τ ↔ ∀ x, (T : (Fin d → ℂ) →ₗ[ℂ] V) x ∈ W :=
  Iff.rfl

theorem multiplicitySpace_mono {W N : Submodule ℂ V} (h : W ≤ N) (d : ℕ)
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    multiplicitySpace ρ W d τ ≤ multiplicitySpace ρ N d τ :=
  fun _ hT x => h (hT x)

/-- **Chain conditions from multiplicities.** Let `τ i`, for `i` in a finite type, be matrix
representations of `K` with finite-dimensional spaces of `K`-intertwiners into `ρ`. Suppose
that for every strict inclusion `W < N` of subspaces stable under `ρ` and `π` some `τ i` has a
`K`-intertwiner into `ρ` with values in `N` and some value outside `W`. Then the stable
subspaces satisfy both the ascending and the descending chain condition. -/
theorem wellFounded_of_exists_intertwiner {ι : Type uι} [Finite ι] (d : ι → ℕ)
    (τ : ∀ i, K →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hfd : ∀ i, FiniteDimensional ℂ (gkIntertwiners ρ (d i) (τ i)))
    (hstep : ∀ W N : GKStableSubspaces ρ π, W < N →
      ∃ i, ∃ T ∈ gkIntertwiners ρ (d i) (τ i), (∀ x, T x ∈ N.val) ∧ ∃ x, T x ∉ W.val) :
    WellFoundedLT (GKStableSubspaces ρ π) ∧ WellFoundedGT (GKStableSubspaces ρ π) := by
  classical
  have := Fintype.ofFinite ι
  let m : GKStableSubspaces ρ π → ℕ := fun W =>
    ∑ i, finrank ℂ (multiplicitySpace ρ W.val (d i) (τ i))
  have hle : ∀ (W N : GKStableSubspaces ρ π), W ≤ N → ∀ i,
      finrank ℂ (multiplicitySpace ρ W.val (d i) (τ i)) ≤
        finrank ℂ (multiplicitySpace ρ N.val (d i) (τ i)) := by
    intro W N h i
    have := hfd i
    exact Submodule.finrank_mono (multiplicitySpace_mono (show W.val ≤ N.val from h) _ _)
  have hm : StrictMono m := by
    intro W N h
    obtain ⟨i, T, hT, hTN, x, hx⟩ := hstep W N h
    refine Finset.sum_lt_sum (fun j _ => hle W N h.le j) ⟨i, Finset.mem_univ i, ?_⟩
    have := hfd i
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (multiplicitySpace_mono (show W.val ≤ N.val from h.le) _ _) fun heq => hx ?_)
    have hTmem : (⟨T, hT⟩ : gkIntertwiners ρ (d i) (τ i)) ∈
        multiplicitySpace ρ N.val (d i) (τ i) := hTN
    rw [← heq] at hTmem
    exact hTmem x
  refine ⟨hm.wellFoundedLT, ?_⟩
  let m' : GKStableSubspaces ρ π → Fin (m ⊤ + 1) := fun W =>
    ⟨m W, Nat.lt_succ_of_le (hm.monotone le_top)⟩
  have hm' : StrictMono m' := fun W N h => Fin.mk_lt_mk.mpr (hm h)
  exact hm'.wellFoundedGT

end GKStableSubspaces

end Langlands.Archimedean
