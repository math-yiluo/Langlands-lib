import Langlands.Analysis.Local.QuotientCosetSum
import Langlands.Analysis.Local.QuotientIntegralSupport
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

/-! # A fixed finite outer sum for integrals on centralizer quotients -/

noncomputable section
open MeasureTheory Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {D : Type w} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
  {H Z : Subgroup G} {A : Subgroup D} {dg : Measure G} {dd : Measure D}

/-- The group `D` is identified with `H` inside the ambient group. The
smaller stabilizer corresponds to `A` inside `D` with the same measure. -/
structure OuterMeasures (O : OrbitMeasure dg H) (e : D ≃ₜ* H)
    (R : OrbitMeasure dg Z) (L : OrbitMeasure dd A) where
  sub : Z ≤ H
  large : MeasurePreserving e dd O.dh
  i : A ≃ₜ* Z
  small : MeasurePreserving i L.dh R.dh
  comm : ∀ x : A, (i x).val = (e x.val).val

/-- In compatible coordinates this value is independent of the representative
of the inner coset. -/
def outerFiber (e : D ≃ₜ* H) (F : LeftQuotient Z → ℂ) (g : G) (q : LeftQuotient A) : ℂ :=
  F (leftQuotientMap Z ((e q.out).val * g))

/-- Choose the representatives before specifying the smaller stabilizer,
the two inner measures or the integrand. -/
def OuterQuotientStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    {H : Subgroup G} {dg : Measure G} [dg.IsHaarMeasure] (O : OrbitMeasure dg H)
    (K : OpenSubgroup G), IsCompact (K : Set G) → ∀ S : Set (LeftQuotient H), IsCompact S →
    ∃ T : Finset G, (∀ g ∈ T, leftQuotientMap H g ∈ S) ∧
      (T : Set G).PairwiseDisjoint (cosetImage H K.toSubgroup) ∧
      (∀ p ∈ S, ∃ g ∈ T, p ∈ cosetImage H K.toSubgroup g) ∧
      ∀ {D : Type w} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
        [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
        {Z : Subgroup G} {A : Subgroup D} {dd : Measure D} [dd.IsHaarMeasure]
        (e : D ≃ₜ* H) (R : OrbitMeasure dg Z) (L : OrbitMeasure dd A)
        (P : OuterMeasures O e R L) (F : LeftQuotient Z → ℂ), StronglyMeasurable F →
        Function.support F ⊆ leftQuotientProjection P.sub ⁻¹' S →
        (∀ (k : K) q, F (rightTranslate Z k.val q) = F q) →
        (Integrable F R.ν ↔ ∀ g ∈ T, Integrable (outerFiber (A := A) e F g) L.ν) ∧
        (Integrable F R.ν → (∫ q, F q ∂R.ν) = ∑ g ∈ T,
          (∫ q, outerFiber e F g q ∂L.ν) * (O.ν.real (cosetImage H K.toSubgroup g) : ℂ))

end Langlands.Endoscopy.Weighted.Unramified
