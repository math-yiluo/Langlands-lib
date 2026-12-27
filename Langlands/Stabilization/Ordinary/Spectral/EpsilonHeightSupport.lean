import Langlands.Stabilization.Ordinary.Spectral.CentralHeightProjection
import Langlands.Stabilization.Ordinary.Spectral.PeriodizedEpsilon

/-! # Ambient support of the realized weighted defect -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1700000

open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Stabilization.Local
open Langlands.Stabilization.Local.HeightChart Langlands.Stabilization.Local.Epsilon
open Langlands.Stabilization.Local.EpsilonSchwartz Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Spectral

universe m n z

variable {G M : Type m} [Group G] [TopologicalSpace G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {A : Type*} [AddCommGroup A] {D : HeightChart G A} {J : Type n} (P : OrbitalChart D J)
  {E : Type z} [AddCommGroup E] [Module ℝ E] {L : AddSubgroup E}
  {F : HeightChart M L} {ι : Type n} (O : OrbitalChart F ι)
  {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
  {p : ι → Y} {q : J → B} {X : Set B} {V : Set ι}
  {I IE : Dist O.compact →ₗ[ℂ] Dist P.compact} {R : Parameters (leviChart O) p}
  {θ : P.compact.Q →ₗ[ℂ] O.almost.Q} {ε : tests00 P.compact q X →ₗ[ℂ] O.almost.Q}
  (hε : Realizes (leviChart O) P.compact p q X V I IE R θ ε)

/-- Ambient heights of the nonzero regular orbital values of a class. -/
def projectedSupport (r : L → A) (a : O.almost.Q) : Set A :=
  (r ∘ O.ht) '' {i | O.almost.eval i a ≠ 0}

include hε in
theorem component_zero_of_regular (a : O.almost.Q) (l : L)
    (h : ∀ i ∈ V, O.ht i = l → O.almost.eval i a = 0) : O.component l a = 0 := by
  apply O.ofCompact_injective
  rw [map_zero, ← map_zero ε]
  apply hε.2.1 0
  intro i hi
  change O.almost.eval i (O.ofCompact (O.component l a)) =
    (IE - I) (O.compact.eval i) 0
  rw [O.eval_ofCompact, O.eval_component, map_zero]
  by_cases he : O.ht i = l
  · rw [h i hi he, mul_zero]
  · simp [point, he]

variable {r : L → A}
  (hcut : ∀ i ∈ V, ∀ g, (IE - I) (O.compact.eval i)
      (P.compact.classOf (D.compactCut (point (r (O.ht i))) g)) =
    (IE - I) (O.compact.eval i) (P.compact.classOf g))

include hε hcut in
theorem projectedSupport_epsilon (f : tests00 P.compact q X)
    (g : SchwartzBruhat G) (hg : P.compact.classOf g = f.val) :
    projectedSupport O r (ε f) ⊆ D.height '' Function.support g := by
  rintro _ ⟨i, hi, rfl⟩
  change O.almost.eval i (ε f) ≠ 0 at hi
  by_contra hn
  apply hi
  have hz : D.compactCut (point (r (O.ht i))) g = 0 := by
    apply Langlands.Hecke.TestFunction.ext
    intro x
    change point (r (O.ht i)) (D.height x) * g x = 0
    by_cases hx : g x = 0
    · rw [hx, mul_zero]
    have hne : D.height x ≠ r (O.ht i) := fun e => hn ⟨x, hx, e⟩
    simp [point, hne]
  have hc : O.component (O.ht i) (ε f) = 0 := by
    apply component_zero_of_regular P O hε
    intro j hj he
    have h := hcut j hj g
    rw [he, hz, map_zero, map_zero, hg] at h
    rw [LinearMap.sub_apply, LinearMap.sub_apply] at h
    exact (hε.1 f j hj).trans h.symm
  have h := O.eval_component (ε f) (O.ht i) i
  rw [hc, map_zero] at h
  simpa only [point, ite_true, one_mul] using h.symm

variable {C : Subgroup G} {Z : Subgroup M} (H : CentralHeightProjection D F C Z)

include hε hcut in
theorem epsilon_coset_of_slice (hr : r = H.proj) (f : tests00 P.compact q X) :
    ε f ∈ cosetClasses O (QuotientAddGroup.mk' (centralPeriods F Z)) := by
  obtain ⟨g, hg⟩ := Submodule.mkQ_surjective _ f.val
  have hs := projectedSupport_epsilon P O hε hcut f g hg
  rw [hr] at hs
  apply H.mem_cosetClasses (isHeightProjection_mk F Z)
    (finite_height_image D (TestFunction.isCompact_support g))
  intro i hi
  exact by_contra fun hn => hi (hs ⟨i, hn, rfl⟩)

include hε hcut in
theorem theta_coset_of_slice (hr : r = H.proj) (f : tests00 P.compact q X) :
    θ f.val ∈ cosetClasses O (QuotientAddGroup.mk' (centralPeriods F Z)) := by
  obtain ⟨c, he⟩ := hε.2.2.2.1
  have hc : O.ofCompact (c f) ∈ cosetClasses O (QuotientAddGroup.mk' (centralPeriods F Z)) := by
    obtain ⟨g, hg⟩ := Submodule.mkQ_surjective _ (c f)
    rw [← hg]
    exact ⟨⟨F.includeTest g, fun _ => ⟨g, fun _ _ => rfl⟩⟩, rfl⟩
  have h := epsilon_coset_of_slice P O hε hcut H hr f
  rw [he, Submodule.add_mem_iff_left _ hc] at h
  exact h

include hε in
theorem epsilon_schwartz_iff_theta (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))
    (f : tests00 P.compact q X) :
    IsSchwartzClass O temp (ε f) ↔ IsSchwartzClass O temp (θ f.val) := by
  obtain ⟨c, he⟩ := hε.2.2.2.1
  rw [he, ← mem_heightClasses_iff, ← mem_heightClasses_iff]
  exact Submodule.add_mem_iff_left _ (compact_mem_heightClasses O _ temp _)

end Langlands.Stabilization.Ordinary.Spectral
