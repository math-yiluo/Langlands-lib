import Langlands.Stabilization.Ordinary.Spectral.LocalSchwartz
import Langlands.Stabilization.Geometric.LocalAlmostEpsilon

/-! # Height slices of a geometrically cuspidal local class -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {ι Y : Type*} [TopologicalSpace Y] {p : ι → Y}

section Slices

variable {B : Type*} [AddCommGroup B] {D : HeightChart G B} (O : OrbitalChart D ι)
  (Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c)))

/-- Compact orbital classes killed by all specified induced geometric distributions. -/
def inducedKernel : Submodule ℂ O.compact.Q := ⨅ c, ⨅ τ ∈ Ind c, LinearMap.ker τ.val

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem mem_inducedKernel {u : O.compact.Q} :
    u ∈ inducedKernel O Ind ↔ ∀ c, ∀ τ ∈ Ind c, τ.val u = 0 := by
  simp only [inducedKernel, Submodule.mem_iInf, LinearMap.mem_ker]

theorem component_mem_inducedKernel {h : Y → B} (hl : IsLocallyConstant h)
    (hh : ∀ i, O.ht i = h (p i)) {x : O.almost.Q} (hx : IsCuspidalOn O h Ind x)
    (y : B) : O.component y x ∈ inducedKernel O Ind := by
  rw [mem_inducedKernel]
  intro c τ hτ
  by_cases e : h c = y
  · subst y
    exact hx c τ hτ
  · have hv : O.component y x ∈ vanishing O.compact (classFilter p c) := by
      have he : ∀ᶠ i in classFilter p c, h (p i) = h c := (hl.eventually_eq c).comap p
      change ∀ᶠ i in classFilter p c, O.compact.eval i (O.component y x) = 0
      filter_upwards [he] with i hi
      rw [eval_component, hh, hi]
      simp [HeightChart.point, e]
    exact (Submodule.mem_dualAnnihilator _).mp τ.property _ hv

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- It suffices that every evaluation after a constant term be one of
the specified induced distributions. -/
theorem comp_mem_annihilator {A : Tests} (C : O.compact.Q →ₗ[ℂ] A.Q)
    (hC : ∀ i, ∃ c, ∃ τ ∈ Ind c, τ.val = (A.eval i).comp C)
    (T : A.Q →ₗ[ℂ] ℂ) : T.comp C ∈ (inducedKernel O Ind).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro u hu
  have he (i : A.Index) : A.eval i (C u) = 0 := by
    obtain ⟨c, τ, hτ, ht⟩ := hC i
    have h := (mem_inducedKernel O Ind).mp hu c τ hτ
    rw [ht] at h
    exact h
  have hz : C u = 0 := by
    obtain ⟨f, hf⟩ := A.kernel.mkQ_surjective (C u)
    rw [← hf] at he ⊢
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [Tests.kernel, Submodule.mem_iInf]
    exact fun i => he i
  rw [LinearMap.comp_apply, hz, map_zero]

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : AddSubgroup E} {D : HeightChart G Λ} (O : OrbitalChart D ι)
  {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
  {h : Y → Λ} {π : Set (O.compact.Q →ₗ[ℂ] ℂ)}

theorem rapid_mod_induced (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    {x : O.almost.Q} (hx : IsCuspidalOn O h Ind x) (hs : IsSchwartzClass O π x)
    {T : O.compact.Q →ₗ[ℂ] ℂ}
    (ht : T ∈ Submodule.span ℂ π ⊔ (inducedKernel O Ind).dualAnnihilator) :
    Rapid (L := Λ.toIntSubmodule) (classCoefficient O T x) := by
  obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp ht
  have hv (y : Λ) : V (O.component y x) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hV _ (component_mem_inducedKernel O Ind hl hh hx y)
  have eq : classCoefficient O (U + V) x = classCoefficient O U x := by
    funext y
    rw [classCoefficient, LinearMap.add_apply, hv, add_zero]
    rfl
  rw [eq]
  exact rapid_of_schwartz_span O hs hU

theorem rapid_cuspidal_difference [DiscreteTopology Λ]
    (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i)) {x : O.almost.Q}
    (hx : IsCuspidalOn O h Ind x) (a : O.compact.Q) {q : O.almost.Q}
    (he : x = O.ofCompact a - q) (hs : IsSchwartzClass O π q)
    {T : O.compact.Q →ₗ[ℂ] ℂ}
    (ht : T ∈ Submodule.span ℂ π ⊔ (inducedKernel O Ind).dualAnnihilator) :
    Rapid (L := Λ.toIntSubmodule) (classCoefficient O T x) := by
  refine rapid_mod_induced O hl hh hx ?_ ht
  intro U hU
  rw [he]
  exact (rapid_iff_linear _).mp (rapid_of_compact_sub O a hs (Submodule.subset_span hU))

end Langlands.Stabilization.Ordinary.Spectral
