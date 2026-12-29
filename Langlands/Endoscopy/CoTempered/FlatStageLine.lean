import Langlands.Endoscopy.GenericIntertwining.NormalizedStep
import Langlands.Endoscopy.GenericIntertwining.FlatTest

/-! # Flat tests for normalized induction in stages -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter MeasureTheory GenericIntertwining GenericIntertwining.Refinement Aubert.General
open scoped _root_.Topology
universe u v

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

/-- Test the inner operator on flat families independently of the ambient group. -/
def InnerFlatTests {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
    {V : Type v} [AddCommGroup V] [Module ℂ V] (S T : Refinement D)
    (e : T.M ≃ₜ* S.M) (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
    (J : ∀ z, (S.inside (family S π hπ z)).representation.IntertwiningMap
      (T.inside (SmoothRep.pullback e (family S π hπ z))).representation)
    (H : Subgroup L) (Ω : Set ℂ) : Prop :=
  letI := D.closedLevi.locallyCompactSpace
  ∀ φ : ∀ z, S.inside (family S π hπ z),
    Flat S.innerParabolic H (fun z => S.innerRep (family S π hπ z)) φ →
    ∀ (l : L) (ℓ : Module.Dual ℂ V),
      let b := fun z => ℓ ((J z (φ z)).1.1 l)
      MeromorphicOn b Ω ∧ ContinuousAt b 0

/-- For an exponential line, separate flat tests give the simultaneous
regularity needed for descent of the normalized Weyl operator. -/
def FlatStageLineStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G]
    {Q L U : Subgroup G} {D : OuterParabolic Q L U}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (S T : Refinement D) (w : L) (e : T.M ≃ₜ* S.M)
    (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
    [MeasurableSpace (WeylQuotient S.N T.N (w : G))]
    [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
    (μ : Measure (WeylQuotient S.N T.N (w : G)))
    (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
    (R : ∀ z, (S.direct (family S π hπ z)).representation.IntertwiningMap
      (T.direct (SmoothRep.pullback e (family S π hπ z))).representation)
    (J : ∀ z, (S.inside (family S π hπ z)).representation.IntertwiningMap
      (T.inside (SmoothRep.pullback e (family S π hπ z))).representation)
    (r : ℂ → ℂ) (s : ℂ) (Ω : Set ℂ) (K : Subgroup G) (H : Subgroup L) (a : S.M → ℝ),
    IsClosed (S.P : Set G) → Continuous S.split.projection →
    IsCompact (K : Set G) → IsOpen (K : Set G) →
    (∀ x : G, ∃ (p : S.P) (k : K), x = p.val * k.val) →
    (∀ l ∈ H, (l : G) ∈ K) →
    (∀ (z : ℂ) (m : S.M), π z m = Complex.exp (z * a m) • π 0 m) →
    Continuous a → (∀ m n : S.M, a (m * n) = a m + a n) →
    (∀ᶠ z in 𝓝[≠] s, ∀ (f : S.direct (family S π hπ z)) (x : G),
      HasWeylIntegral (π z) S.N T.N (w : G) μ f.1.1 x (r z • (R z f).1.1 x)) →
    (∀ᶠ z in 𝓝[≠] s, ∀ φ : S.inside (family S π hπ z),
      HasWeylIntegral ((π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom)
        (S.N.subgroupOf L) (T.N.subgroupOf L) w ν φ.1.1 1 (r z • (J z φ).1.1 1)) →
    (∀ f : ∀ z, S.direct (family S π hπ z), Flat S.ambientParabolic K π f →
      ∀ (x : G) (ℓ : Module.Dual ℂ V),
        let b := fun z => ℓ ((R z (f z)).1.1 x)
        MeromorphicOn b Ω ∧ ContinuousAt b 0) →
    InnerFlatTests S T e π hπ J H Ω →
    StageLine S T w e π hπ μ ν R J r s Ω

end Langlands.Endoscopy.CoTempered
