import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Mathlib.Analysis.Meromorphic.Basic

/-! # Normalized Weyl operators in a common outer Levi -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter MeasureTheory Aubert.General
open scoped _root_.Topology

universe u v

namespace Refinement

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The smooth representation of the source Levi at the parameter `z`, on a
carrier common to all parameters. -/
abbrev family (S : Refinement D) (π : ℂ → Representation ℂ S.M V)
    (hπ : ∀ z, IsSmooth (π z)) (z : ℂ) : SmoothRep.{0,u,v} ℂ S.M :=
  SmoothRep.of (π z) (hπ z)

/-- Ambient and inner normalized operators along one line of inducing data.
Near `s`, away from `s`, both are `r z`⁻¹ times the Weyl integral for the same
representative, with the given quotient measures. Every section at zero extends
to a family whose ambient values and inner values on slices have meromorphic
coefficients on `Ω`, continuous at zero. -/
structure StageLine [SecondCountableTopology G] (S T : Refinement D) (w : L)
    (e : T.M ≃ₜ* S.M) (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
    [MeasurableSpace (WeylQuotient S.N T.N (w : G))]
    [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
    (μ : Measure (WeylQuotient S.N T.N (w : G)))
    (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
    (R : ∀ z, (S.direct (family S π hπ z)).representation.IntertwiningMap
      (T.direct (SmoothRep.pullback e (family S π hπ z))).representation)
    (J : ∀ z, (S.inside (family S π hπ z)).representation.IntertwiningMap
      (T.inside (SmoothRep.pullback e (family S π hπ z))).representation)
    (r : ℂ → ℂ) (s : ℂ) (Ω : Set ℂ) : Prop where
  ambient : ∀ᶠ z in 𝓝[≠] s, ∀ (f : S.direct (family S π hπ z)) (x : G),
    HasWeylIntegral (π z) S.N T.N (w : G) μ f.1.1 x (r z • (R z f).1.1 x)
  inner : ∀ᶠ z in 𝓝[≠] s, ∀ φ : S.inside (family S π hπ z),
    HasWeylIntegral ((π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom)
      (S.N.subgroupOf L) (T.N.subgroupOf L) w ν φ.1.1 1 (r z • (J z φ).1.1 1)
  regular : ∀ f₀ : S.direct (family S π hπ 0), ∃ f : ∀ z, S.direct (family S π hπ z),
    f 0 = f₀ ∧ ∀ (x : G) (ℓ : Module.Dual ℂ V),
      let a := fun z => ℓ ((R z (f z)).1.1 x)
      let b := fun z => ℓ ((J z (S.slice (family S π hπ z) x (f z))).1.1 1)
      MeromorphicOn a Ω ∧ MeromorphicOn b Ω ∧ ContinuousAt a 0 ∧ ContinuousAt b 0

end Refinement

open Refinement

/-- KMSW Lemma 2.7.1, case of a representative in the common outer Levi, for
normalized operators at the parameter zero: the ambient operator is induced
from the inner one through normalized induction in stages. -/
def NormalizedStepStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] {Q L U : Subgroup G}
    {D : OuterParabolic Q L U} (S T : Refinement D) (w : L) (K : Subgroup L)
    [CompactSpace K], w ∈ K → IsClosed (S.M : Set G) →
    Jacquet.Localization.IsLimitOfCompactSubgroups T.N →
    ∀ (e : T.M ≃ₜ* S.M)
      [MeasurableSpace (WeylQuotient S.N T.N (w : G))]
      [BorelSpace (WeylQuotient S.N T.N (w : G))]
      [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
      [BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
      (μ : Measure (WeylQuotient S.N T.N (w : G)))
      (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)),
      μ.map (S.weylQuotientEquiv T w) = ν →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
      (R : ∀ z, (S.direct (family S π hπ z)).representation.IntertwiningMap
        (T.direct (SmoothRep.pullback e (family S π hπ z))).representation)
      (J : ∀ z, (S.inside (family S π hπ z)).representation.IntertwiningMap
        (T.inside (SmoothRep.pullback e (family S π hπ z))).representation)
      (r : ℂ → ℂ) (s : ℂ) (Ω : Set ℂ),
      IsPreconnected Ω → s ∈ Ω → 0 ∈ Ω → (∀ᶠ z in 𝓝[≠] s, r z ≠ 0) →
      StageLine S T w e π hπ μ ν R J r s Ω →
      R 0 = induce (J 0)

end Langlands.Endoscopy.GenericIntertwining
