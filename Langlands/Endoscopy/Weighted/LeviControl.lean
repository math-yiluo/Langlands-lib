import Langlands.Endoscopy.Weighted.ParabolicIncidence
import Langlands.Endoscopy.Weighted.UnitIntegrability

/-! # Control of a shifted orbit by a Levi integral -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w s r

/-- Compatible integration in stages and a contracting chart at a central
translate of a point admitting unweighted orbital integration. -/
def LeviControl {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (H Z : Subgroup G)
    (ν : Measure (LeftQuotient Z)) (ω : G →* ℂˣ) (p : X) : Prop :=
  ∃ (M : Type w) (_ : Group M) (_ : TopologicalSpace M) (_ : IsTopologicalGroup M)
    (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : T2Space M) (_ : LocallyCompactSpace M)
    (_ : SecondCountableTopology M) (A : Subgroup M) (dg : Measure G) (_ : dg.IsHaarMeasure)
    (dm : Measure M) (_ : dm.IsHaarMeasure) (O : OrbitMeasure dg H) (j : M ≃ₜ* H)
    (R : OrbitMeasure dg Z) (L : OrbitMeasure dm A) (_ : OuterMeasures O j R L)
    (Y : Type s) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : TwistedSpace M Y)
    (D : Type r) (_ : TopologicalSpace D) (_ : T2Space D) (_ : LocallyCompactSpace D)
    (ι : Y → X) (π : Y → D) (N : Subgroup G) (t : G) (K : Set G) (y : Y) (z : M),
    ν = R.ν ∧ B.IsTopological ∧ C.IsTopological ∧ Continuous π ∧
    (∀ m x, π (C.conj m x) = π x) ∧
    (∀ m x, ι (C.left m x) = B.left (j m).val (ι x)) ∧
    (∀ m x, ι (C.right x m) = B.right (ι x) (j m).val) ∧
    ContractingRadical B ι N t ∧ IsCompact K ∧
    (∀ g : G, ∃ m ∈ H, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k) ∧
    z ∈ Subgroup.center M ∧ p = ι (C.left z y) ∧ IsolatedRadical B ι N π (π (C.left z y)) ∧
    ∀ f : SchwartzBruhat Y, Integrable (fun q : LeftQuotient A =>
      f (C.conj q.out y) * (ω (j q.out).val : ℂ)) L.ν

/-- The compact set in the chart may differ from the right level of the
integrand. Neither one has to give the level of a unit test. -/
def LeviControlStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {X : Type v} [TopologicalSpace X] [T2Space X] {B : TwistedSpace G X}
    {H Z : Subgroup G} {ν : Measure (LeftQuotient Z)} {ω : G →* ℂˣ} {p : X},
    LeviControl.{u,v,w,s,r} B H Z ν ω p → Z ≤ H ∧
    ∀ (hp : Z ≤ B.centralizer p) (hω : ∀ z : Z, ω z = 1) (f : SchwartzBruhat X)
      (v : G → ℂ) (hv : ∀ z : Z, ∀ g, v (z.val * g) = v g) (K : OpenSubgroup G),
      IsCompact (K : Set G) → (∀ k ∈ K, ω k = 1) →
      (∀ k ∈ K, ∀ x, f (B.conj k x) = f x) →
      (∀ m : H, ∀ g k, k ∈ K → v (m.val * g * k) = v g) →
      Integrable (twistedIntegrand B p Z hp ω hω f v hv) ν

end Langlands.Endoscopy.Weighted.Unramified
