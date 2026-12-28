import Langlands.Stabilization.Geometric.Descent.ProjectedIsolation

/-! # Cancellation by separation before coefficient comparison -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A} {g : T.space}
    {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {R : QuotientChoices Q}

namespace StableRemainder

variable {a : A.ΔE} (J : StableRemainder W C V g R a)

/-- The mass computed before any comparison on descendants. -/
def mass : ℂ := ∑ᶠ d, J.orbits.summand R d

theorem integrates_mass (hsc : G.toMultipleGroup.SimplyConnectedDerived) :
    m.Integrates J.value (J.mass * A.endoscopic a g) := by
  have hi (d) : (m.along J.period).Integrates (J.test.row R d)
      (J.orbits.summand R d * A.endoscopic a g * 1) := by
    rw [mul_one]
    exact J.test.integrates_row R hsc d
  have ht := (Volume.integrates_finsum_of_ne_zero hi J.finite one_ne_zero).2
  rw [mul_one, ← finsum_mul] at ht
  exact Volume.integrates_along ht

end StableRemainder

namespace CharacterReduction

variable {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {X : CharacterReduction M V D A} {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} {f : normOne q.globalKernel S → U.space} {L : O.Test V g}

namespace Partition

/-- Group the unassigned labels of all translates by other projected
 indices. Only indices with nonzero projected mass must belong to `E`. -/
structure ProjectedRows (N : X.Partition R f L) (E : Set A.ΔE) where
  other : Finset A.ΔE
  different : e ∉ other
  rows : ∀ a : ↥other, StableRemainder W (X.fixed W.b) V g R a.val
  support : ∀ a, (rows a).mass ≠ 0 → a.val ∈ E
  index : normOne q.globalKernel S → D.ΔE → Option ↥other
  unused : ∀ z, ∀ b ∈ N.labels z, N.index z b = none → index z b = none →
    (X.plain W.b).residualTerm elliptic (f z) b = 0
  grouped : ∀ z (a : ↥other),
    (∑ b ∈ ((N.labels z).filter (fun b => N.index z b = none)).filter
      (fun b => index z b = some a), (X.plain W.b).residualTerm elliptic (f z) b) *
        weight (ζ := χ) z = (rows a).value z

namespace ProjectedRows

variable {N : X.Partition R f L} {E : Set A.ΔE} (H : N.ProjectedRows E)

theorem regroup (z : normOne q.globalKernel S) :
    N.remainder z = ∑ a : ↥H.other, (H.rows a).value z := by
  let t := (N.labels z).filter (fun b => N.index z b = none)
  have hz : (∑ b ∈ t.filter (fun b => H.index z b = none),
      (X.plain W.b).residualTerm elliptic (f z) b) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨hb, h⟩ := Finset.mem_filter.mp hb
    exact H.unused z b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2 h
  unfold remainder
  rw [← Finset.sum_fiberwise t (H.index z), Fintype.sum_option, hz, zero_add, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => H.grouped z a)

include H in
/-- Other rows integrate to zero, including a row with zero mass whose
 test evaluation may be nonzero. -/
theorem cancels (hg : g ∈ projectedTests (X.fixed W.b) e E)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived) : N.Cancels := by
  have hi (a : ↥H.other) : m.Integrates (H.rows a).value 0 := by
    have hi := (H.rows a).integrates_mass hsc
    by_cases hc : (H.rows a).mass = 0
    · rwa [hc, zero_mul] at hi
    · have hne : a.val ≠ e := fun he =>
        H.different (Eq.mp (congrArg (fun t => t ∈ H.other) he) a.property)
      rwa [hg.2 a.val (H.support a hc) hne, mul_zero] at hi
  have ht := Volume.Integrates.weighted (fun _ => 1) hi
  simp only [finsum_eq_sum_of_fintype, one_mul, Finset.sum_const_zero] at ht
  have hz : (∑ᶠ (a) (_ : a ≠ e), (X.fixed W.b).residualTerm elliptic g a) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    by_cases ha : a = e
    · simp [ha]
    · simp [hg.1.2 a ha]
  rw [Cancels, hz]
  exact ht.congr fun z => (H.regroup z).symm

end ProjectedRows
end Partition

/-- A projected expansion on a class of tests. The discrete set is uniform
 in the test. The lists of active rows and their labels may vary. -/
structure ProjectedExpansion (X : CharacterReduction M V D A)
    {Y : StableSum W (X.fixed W.b) B} (O : Y.PlainOrbits) (R : QuotientChoices Q)
    (Ω : Set T.space) where
  support : Set A.ΔE
  discrete : T.DiscreteIndices support
  group : ∀ g ∈ Ω, ∃ f : normOne q.globalKernel S → U.space,
    Projects V (f 1) g ∧ (∀ z, f z ∈ U.adm) ∧
    (∀ z x, (f z).val x = (f 1).val (shift z x)) ∧
    ∃ L : O.Test V g, ∃ N : X.Partition R f L, Nonempty (N.ProjectedRows support)

namespace ProjectedExpansion

variable {Ω : Set T.space} (H : X.ProjectedExpansion O R Ω)

theorem extract (hsc : G.toMultipleGroup.SimplyConnectedDerived) (hg : g ∈ Ω)
    (hs : g ∈ projectedTests (X.fixed W.b) e H.support) :
    A.endoscopic e g ≠ 0 ∧ ∃ f : normOne q.globalKernel S → U.space,
      Projects V (f 1) g ∧ (∀ z, f z ∈ U.adm) ∧
      (∀ z x, (f z).val x = (f 1).val (shift z x)) ∧
      ∃ L : O.Test V g, ∃ N : X.Partition R f L, N.Cancels := by
  obtain ⟨f, hp, hf, ht, L, N, ⟨H'⟩⟩ := H.group g hg
  exact ⟨hs.1.1.trans_ne one_ne_zero, f, hp, hf, ht, L, N, H'.cancels hs hsc⟩

end ProjectedExpansion
end CharacterReduction
end Langlands.Stabilization.Geometric.Descent
