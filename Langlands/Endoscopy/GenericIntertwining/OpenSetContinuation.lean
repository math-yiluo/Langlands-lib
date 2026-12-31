import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction

/-! # From compact numerators on an open set to meromorphic intertwining maps -/

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v w

/-- Construct same-Levi intertwining families from the initial open sets of
integration and a finite expansion of each cleared compact restriction there. -/
def OpenSetContinuationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {M K : Subgroup G} {ι : Type w} [Fintype ι]
    (π : Representation ℂ M V) (H : M →* Multiplicative (ι → ℤ)) (q : ℝ)
    (S : Set (LeviParabolic M))
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    (μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)),
    (∀ P ∈ S, P.HeightData K H) →
    (∀ P ∈ S, ∀ Q ∈ S,
      ∃ (C : Set (ι → ℂ)) (D : (ι → ℂ) → ℂ)
        (A : ∀ s : C, (P.toParabolic.ind (unramifiedTwist π H q s.val)).IntertwiningMap
          (Q.toParabolic.ind (unramifiedTwist π H q s.val))),
        IsOpen C ∧ C.Nonempty ∧ AnalyticOnNhd ℂ D Set.univ ∧ (∀ s : C, D s.val ≠ 0) ∧
        (∀ s : C, P.Realizes Q (unramifiedTwist π H q s.val) (μ P Q) (A s)) ∧
        ∀ f : ∀ s, P.toParabolic.sections (unramifiedTwist π H q s),
          P.Flat K (unramifiedTwist π H q) f →
          ∃ (n : ℕ) (a : Fin n → (ι → ℂ) → ℂ) (v : Fin n → K → V),
            (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧
            ∀ s : C, D s.val • Q.toParabolic.restrictTo K (unramifiedTwist π H q s.val)
              (A s (f s.val)) = ∑ i, a i s.val • v i) →
    ∃ J : ∀ s, SameLeviFamily M (unramifiedTwist π H q s),
      SameLeviFamily.MeromorphicOn K S (unramifiedTwist π H q) J ∧
      SameLeviFamily.RealizesOn S (unramifiedTwist π H q) μ J

end Langlands.Endoscopy.GenericIntertwining
