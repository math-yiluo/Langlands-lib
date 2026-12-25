import Langlands.Stabilization.Local.WeightedCharacters.CompactComparison

/-! # Comparing the two recursions for invariant characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Classical Finset

universe u v w x z t

variable {Λ : Type w} [PartialOrder Λ] [Fintype Λ]
    {A : Λ → Tests.{u,v}} {B : Λ → Tests.{x,z}}
    {V : Type t} [AddCommGroup V] [Module ℂ V]

/-- The full sum over all Levis splits into the diagonal term, which is the
orbital projection, and the proper terms; the terms outside the order vanish. -/
private lemma sum_split (C : CompactSystem A) (T : CompactSystem.Row A V) (g : Λ)
    (f : (A g).Test) : ∑ l, T l (C.cφ l g f) =
      T g ((A g).classOf f) + ∑ l ∈ univ.filter (· < g), T l (C.cφ l g f) := by
  rw [← sum_filter_add_sum_filter_not univ (· < g), add_comm]
  congr 1
  rw [sum_eq_single g]
  · rw [C.diag]
  · intro l hl hne
    have hle : ¬ l ≤ g := fun hle => (mem_filter.mp hl).2 (lt_of_le_of_ne hle hne)
    rw [C.off l g hle, LinearMap.zero_apply, map_zero]
  · intro hg
    exact absurd (mem_filter.mpr ⟨mem_univ g, lt_irrefl g⟩) hg

/-- The recursion VIII.1.5(1) is equivalent to the expansion with the
diagonal included. -/
private lemma expansion_iff {C : CompactSystem A} {φ : ∀ g, (A g).Test →ₗ[ℂ] V}
    {T : CompactSystem.Row A V} : C.Recursion φ T ↔ C.Expansion φ T := by
  constructor
  · intro h g f
    rw [sum_split C T g f, h g f, sub_add_cancel]
  · intro h g f
    rw [h g f, sum_split C T g f, add_sub_cancel_right]

/-- A solution on orbital classes agrees with the recursion on representatives. -/
lemma eq_compactTheta {C : CompactSystem A} {φ : ∀ g, (A g).Test →ₗ[ℂ] V}
    {T : CompactSystem.Row A V} (h : C.Recursion φ T) : T = C.compactTheta φ := by
  funext g
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    apply LinearMap.ext
    intro q
    have hr : (A g).classOf (CompactSystem.representative (A g) q) = q :=
      LinearMap.congr_fun ((A g).classOf.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (A g).kernel.mkQ_surjective)).choose_spec q
    conv_lhs => rw [← hr, h]
    unfold CompactSystem.compactTheta
    rw [WellFounded.fix_eq]
    unfold CompactSystem.step
    rw [sum_filter]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l < g
    · rw [ite_eq_left hl, dite_eq_left hl, ih l hl]
      rfl
    · simp [hl]

namespace CharacterMaps

variable (D : CharacterMaps A B) {θ : ∀ l, CompactSystem.Row A (B l).Q}

/-- The comparison maps vanish outside the Levi order. -/
lemma theta_off (h : ∀ l, D.compact.Recursion (D.phi l) (θ l))
    (l g : Λ) (hl : ¬ l ≤ g) : θ l g = 0 := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := (A g).kernel.mkQ_surjective q
    change θ l g ((A g).classOf f) = 0
    rw [h l, phi, D.ordinary.off l g hl, LinearMap.comp_apply, LinearMap.zero_apply,
      sum_eq_zero, sub_zero]
    intro p hp
    have hpg := (mem_filter.mp hp).2
    rw [ih p hpg (fun hle => hl (hle.trans hpg.le)), LinearMap.zero_apply]

/-- On the diagonal the comparison map is the orbital projection after inclusion. -/
lemma theta_diag (h : ∀ l, D.compact.Recursion (D.phi l) (θ l))
    (g : Λ) (f : (A g).Test) : θ g g ((A g).classOf f) = (B g).classOf (D.incl g f) := by
  rw [h g, phi, D.ordinary.diag g, LinearMap.comp_apply, sum_eq_zero, sub_zero]
  intro p hp
  rw [D.theta_off h g p (not_le_of_gt (mem_filter.mp hp).2), LinearMap.zero_apply]

private lemma comparison_apply (h : ∀ l, D.compact.Recursion (D.phi l) (θ l))
    (I : CompactSystem.Row B ℂ) (g : Λ) (f : (A g).Q) :
    comparison I θ g f = ∑ l, I l (θ l g f) := by
  simp only [comparison, LinearMap.sum_apply, LinearMap.comp_apply]
  refine sum_subset (filter_subset _ _) fun l _ hl => ?_
  rw [D.theta_off h l g (by simpa using hl), LinearMap.zero_apply, map_zero]

/-- The sum of invariant characters applied to the comparison maps solves the
compact recursion for the restricted ordinary character. -/
lemma comparison_recursion (h : ∀ l, D.compact.Recursion (D.phi l) (θ l))
    {J : ∀ g, (B g).Test →ₗ[ℂ] ℂ} {I : CompactSystem.Row B ℂ}
    (hI : D.ordinary.Recursion J I) :
    D.compact.Recursion (fun g => (J g).comp (D.incl g)) (comparison I θ) := by
  apply expansion_iff.mpr
  intro g f
  rw [LinearMap.comp_apply, expansion_iff.mp hI]
  simp_rw [D.comparison_apply h]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  change I l (D.phi l g f) = _
  rw [expansion_iff.mp (h l), map_sum]

private lemma trace_recursion (m : Λ) (τ : (B m).Q →ₗ[ℂ] ℂ) :
    D.ordinary.Recursion (fun g => τ.comp (D.ordinary.cφ m g)) (Pi.single m τ) := by
  apply expansion_iff.mpr
  intro g f
  rw [sum_eq_single m]
  · rw [Pi.single_eq_same, LinearMap.comp_apply]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, LinearMap.zero_apply]
  · simp

private lemma compact_trace_recursion (h : ∀ l, D.compact.Recursion (D.phi l) (θ l))
    (m : Λ) (τ : (B m).Q →ₗ[ℂ] ℂ) :
    D.compact.Recursion (fun g => τ.comp (D.phi m g)) (fun g => τ.comp (θ m g)) := by
  intro g f
  simp only [LinearMap.comp_apply, h m g f, map_sub, map_sum]

end CharacterMaps

theorem compactComparison : CompactComparisonStatement.{u,v,w,x,z} := by
  intro Λ _ _ A B D θ h
  refine ⟨fun l => eq_compactTheta (h l), D.theta_off h, D.theta_diag h, ?_, ?_⟩
  · intro J I hI
    have hc := D.comparison_recursion h hI
    exact ⟨eq_compactTheta hI, hc, (eq_compactTheta hc).symm⟩
  · intro m τ
    have hi := D.trace_recursion m τ
    have hc := D.compact_trace_recursion h m τ
    dsimp only [CharacterMaps.invariant, CharacterMaps.compactInvariant]
    rw [← eq_compactTheta hi, ← eq_compactTheta hc]
    exact ⟨hi, Pi.single_eq_same _ _, fun _ hg => Pi.single_eq_of_ne hg _, hc, fun _ => rfl⟩

end Langlands.Stabilization.Local.WeightedCharacters
