import Langlands.Endoscopy.Weighted.CentralProjection.ClassPartition
import Langlands.Endoscopy.Weighted.IntegralNormalization
import Langlands.Endoscopy.ActionOrbital

/-! # Class sums of weighted orbital integrals on a central covering -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration ActionOrbital MulAction MeasureTheory MeasureTheory.Measure

universe u v w z i k l m n

/-- Haar data before taking quotients, with the compatible quotient measures. -/
structure MatchedHaar {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (j : H →* G) (T : Subgroup G) (S : Subgroup H) (a : G)
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    (ν : Measure (LeftQuotient T)) (ν' : Measure (LeftQuotient S)) where
  closedT : IsClosed (T : Set G)
  closedS : IsClosed (S : Set H)
  dg : Measure G
  dh : Measure H
  dt : Measure T
  ds : Measure S
  [hg : IsHaarMeasure dg]
  [hh : IsHaarMeasure dh]
  [ht : IsHaarMeasure dt]
  [hs : IsHaarMeasure ds]
  [rt : IsMulRightInvariant dt]
  [rs : IsMulRightInvariant ds]
  [regT : dt.Regular]
  [regS : ds.Regular]
  compatible : IsCompatible T dg dt ν
  compatible' : IsCompatible S dh ds ν'
  product : LocalProduct j T S a dg dh dt ds

/-- Summing the Arthur integrals over the covering Levi classes. The scalar
coefficient may include a discriminant factor and depends on the ambient class. -/
def ClassSumStatement : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {A : Type w} {B : Type z} [MulAction G A] [MulAction H B]
    {I : Type i} {J : Type k} [Fintype I] [Fintype J] (j : H →* G) [j.range.Normal],
    Continuous j → ∀ (M : Subgroup G), GeneratesModuloCover j M →
    ∀ (f : B → A), Function.Injective f → (∀ h b, f (h • b) = j h • f b) →
    ∀ (X : Set A) (Y : Set B), f '' Y = X →
    ∀ (x : I → A) (y : J → B), ClassRepresentatives M X x →
      ClassRepresentatives (M.comap j) Y y → (∀ i, stabilizer G (x i) ≤ M) →
    ∀ (D : ClassAssignment M f x y)
      [∀ i, MeasurableSpace (LeftQuotient (stabilizer G (x i)))]
      [∀ i, BorelSpace (LeftQuotient (stabilizer G (x i)))]
      [∀ r, MeasurableSpace (LeftQuotient (stabilizer H (y r)))]
      [∀ r, BorelSpace (LeftQuotient (stabilizer H (y r)))]
      (ν : ∀ i, Measure (LeftQuotient (stabilizer G (x i))))
      (ν' : ∀ r, Measure (LeftQuotient (stabilizer H (y r)))),
    (∀ i, ∀ r : Fiber D.p i, MatchedHaar j (stabilizer G (x i)) (stabilizer H (y r.val))
      (D.a r.val) (ν i) (ν' r.val)) →
    ∀ {P : Type l} [Finite P] {V : Type m} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      {W : Type n} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
      (μ : Measure V) [μ.IsAddHaarMeasure] (μ' : Measure W) [μ'.IsAddHaarMeasure]
      (e : W ≃ₗ[ℝ] V), μ = μ'.map e →
    ∀ (Z : ∀ i, LeftQuotient (stabilizer G (x i)) → P → V)
      (Z' : ∀ r, LeftQuotient (stabilizer H (y r)) → P → W),
    (∀ r h, ∃ t : V, ∀ p, Z (D.p r) (Quotient.mk _ (D.a r * j h)) p =
      t + e (Z' r (Quotient.mk _ h) p)) →
    ∀ (U : Set A) (U' : Set B), (∀ b, f b ∈ U ↔ b ∈ U') →
    (∀ i, Integrable (arthurIntegrand μ (Z i) (orbitFunction G (x i) (unitTest U))) (ν i)) →
    ∀ c : I → ℂ,
      (∑ i, c i * arthurIntegral (ν i) μ (Z i) (orbitFunction G (x i) (unitTest U))) =
      ∑ r, c (D.p r) * arthurIntegral (ν' r) μ' (Z' r) (orbitFunction H (y r) (unitTest U'))

end Langlands.Endoscopy.Weighted.CentralProjection
