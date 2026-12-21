import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation
import Langlands.Endoscopy.GenericIntertwining.LeviChambers
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist

/-! # Meromorphic continuation of the same-Levi integrals along unramified twists

For a family `std` of standard parabolic decompositions, a representation `π` of the
standard Levi factor `M = (std i).M` and a homomorphism `H : M →* Multiplicative (κ → ℤ)`,
the predicate that, for the decompositions `S = P(M)`, every compact open subgroup `K`
with `G = Q.P K` for `Q` in `S` and all invariant measures on the quotients
`(N_Q ∩ N_{Q'}) \ N_{Q'}`, the same-Levi integrals of the twists
`π_s = π ⊗ q^{-⟨s, H(·)⟩}` are realized, on an open set of parameters, by a family
`J_s` that is meromorphic in the compact picture.
-/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v w x

/-- Meromorphic continuation of the same-Levi integrals for the twists
`unramifiedTwist π H q s` of `π`, on `S = parabolicsWithLevi std (std i).M`: for every
compact open subgroup `K` with `G = Q.P K` for `Q` in `S`, every choice of Borel measures
`μ Q Q'` on the quotients `(N_Q ∩ N_{Q'}) \ N_{Q'}` that, for `Q, Q'` in `S`, are nonzero,
finite on compact sets and invariant under right translation by `N_{Q'}`, there are
same-Levi families `J s` for the twists, meromorphic on `S` in the compact picture of `K`
(`SameLeviFamily.MeromorphicOn`) and given by the same-Levi integrals for `μ` on an open
set of parameters (`SameLeviFamily.RealizesOn`). -/
def HasUnramifiedContinuation {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {ι : Type x} (std : ι → Parabolic G)
    (i : ι) {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (std i).M V)
    {κ : Type w} [Fintype κ] (H : (std i).M →* Multiplicative (κ → ℤ)) (q : ℝ) : Prop :=
  ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
    (∀ Q ∈ parabolicsWithLevi std (std i).M, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    ∀ [∀ Q Q' : LeviParabolic (std i).M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
      [∀ Q Q' : LeviParabolic (std i).M, BorelSpace (WeylQuotient Q.N Q'.N 1)]
      (μ : ∀ Q Q' : LeviParabolic (std i).M, Measure (WeylQuotient Q.N Q'.N 1)),
      (∀ Q ∈ parabolicsWithLevi std (std i).M, ∀ Q' ∈ parabolicsWithLevi std (std i).M,
        μ Q Q' ≠ 0 ∧ IsFiniteMeasureOnCompacts (μ Q Q') ∧
          ∀ n : Q'.N, MeasurePreserving
            (QuotientIntegration.rightTranslate ((movedRadical Q.N 1).subgroupOf Q'.N) n)
            (μ Q Q') (μ Q Q')) →
      ∃ J : ∀ s, SameLeviFamily (std i).M (unramifiedTwist π H q s),
        SameLeviFamily.MeromorphicOn K (parabolicsWithLevi std (std i).M)
            (unramifiedTwist π H q) J ∧
          SameLeviFamily.RealizesOn (parabolicsWithLevi std (std i).M)
            (unramifiedTwist π H q) μ J

end Langlands.Endoscopy.GenericIntertwining
