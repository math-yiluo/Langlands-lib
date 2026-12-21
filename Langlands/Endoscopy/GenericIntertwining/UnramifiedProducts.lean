import Langlands.Endoscopy.GenericIntertwining.UnramifiedContinuation
import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

/-! # Products of the same-Levi integrals along unramified twists

The compatibility of a family of invariant measures on the quotients
`(N_Q ∩ N_{Q'}) \ N_{Q'}` with a distance on parabolic decompositions: iterated integrals
over the quotients for `(Q, Q')` and `(Q', Q'')` equal the integral over the quotient for
`(Q, Q'')` whenever the distance from `Q` to `Q''` is the sum of the distances through
`Q'`. For a family `std` of standard parabolic decompositions, a representation `π` of
`M = (std i).M` and a block valuation `H`, the predicate that for such measures every
meromorphic family realizing the same-Levi integrals of the twists `π ⊗ q^{-⟨s, H(·)⟩}` on
`P(M)` is, on a dense open set of parameters, multiplicative where the chamber distance is
additive and the identity on the diagonal.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v w x

/-- The measures `μ Q Q'` on the quotients `(N_Q ∩ N_{Q'}) \ N_{Q'}` are compatible on `S`
with the distance `d`: `μ Q Q` has total mass one for `Q` in `S`, and for `Q, Q', Q''` in
`S` with `d Q Q'' = d Q Q' + d Q' Q''` and every continuous function `φ : G → [0, ∞]`
invariant under left translation by `N_Q`,
`∫_{(N_Q ∩ N_{Q''}) \ N_{Q''}} φ = ∫_{(N_{Q'} ∩ N_{Q''}) \ N_{Q''}} ∫_{(N_Q ∩ N_{Q'}) \ N_{Q'}} φ(x y) dx dy`,
where `F`, `F₁ y` and `F'` are the functions on the quotients that these integrands
induce. -/
def LeviParabolic.MeasuresCompatibleOn {G : Type u} [Group G] [TopologicalSpace G]
    {M : Subgroup G} (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    [∀ Q Q' : LeviParabolic M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    (μ : ∀ Q Q' : LeviParabolic M, Measure (WeylQuotient Q.N Q'.N 1)) : Prop :=
  (∀ Q ∈ S, μ Q Q Set.univ = 1) ∧
  ∀ Q ∈ S, ∀ Q' ∈ S, ∀ Q'' ∈ S, d Q Q'' = d Q Q' + d Q' Q'' →
    ∀ φ : G → ℝ≥0∞, Continuous φ → (∀ n ∈ Q.N, ∀ g : G, φ (n * g) = φ g) →
    ∀ (F : WeylQuotient Q.N Q''.N 1 → ℝ≥0∞) (F₁ : Q''.N → WeylQuotient Q.N Q'.N 1 → ℝ≥0∞)
      (F' : WeylQuotient Q'.N Q''.N 1 → ℝ≥0∞),
      (∀ y : Q''.N, F (Quotient.mk _ y) = φ y) →
      (∀ (y : Q''.N) (x : Q'.N), F₁ y (Quotient.mk _ x) = φ ((x : G) * y)) →
      (∀ y : Q''.N, F' (Quotient.mk _ y) = ∫⁻ z, F₁ y z ∂(μ Q Q')) →
      ∫⁻ z, F z ∂(μ Q Q'') = ∫⁻ z, F' z ∂(μ Q' Q'')

/-- Products of the same-Levi integrals for the twists `unramifiedTwist π H q s` of `π`, on
`S = parabolicsWithLevi std (std i).M`: for every compact open subgroup `K` with
`G = Q.P K` for `Q` in `S`, every choice of Borel measures `μ Q Q'` on the quotients
`(N_Q ∩ N_{Q'}) \ N_{Q'}` that, for `Q, Q'` in `S`, are nonzero, finite on compact sets
and invariant under right translation by `N_{Q'}`, and that are compatible on `S` with the
chamber distance (`LeviParabolic.MeasuresCompatibleOn`), and every family `J_s` that is
meromorphic on `S` in the compact picture and realizes the same-Levi integrals for `μ`
there, there is a dense open set of parameters `s` on which `J_s` is multiplicative on the
triples of `S` where the chamber distance is additive and `(J_s)_{Q|Q}` is the identity
for `Q` in `S`. -/
def HasUnramifiedProducts {G : Type u} [Group G] [TopologicalSpace G]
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
      LeviParabolic.MeasuresCompatibleOn (parabolicsWithLevi std (std i).M)
        (chamberDistance std (std i).M) μ →
      ∀ J : ∀ s, SameLeviFamily (std i).M (unramifiedTwist π H q s),
        SameLeviFamily.MeromorphicOn K (parabolicsWithLevi std (std i).M)
            (unramifiedTwist π H q) J →
        SameLeviFamily.RealizesOn (parabolicsWithLevi std (std i).M)
            (unramifiedTwist π H q) μ J →
        ∃ O : Set (κ → ℂ), IsOpen O ∧ Dense O ∧ ∀ s ∈ O,
          (J s).AdditiveOn (parabolicsWithLevi std (std i).M) (chamberDistance std (std i).M) ∧
          ∀ Q ∈ parabolicsWithLevi std (std i).M,
            ∀ f : Q.toParabolic.sections (unramifiedTwist π H q s), J s Q Q f = f

end Langlands.Endoscopy.GenericIntertwining
