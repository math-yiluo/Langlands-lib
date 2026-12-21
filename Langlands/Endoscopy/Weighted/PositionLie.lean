import Langlands.Endoscopy.Weighted.PositionIntegral
import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! # The weighted Lie integral at a centralizer position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory MeasureTheory.Measure _root_.Topology QuotientIntegration MulAction ActionOrbital

universe s u v l b a w t

/-- At one position the test and discriminant are taken in the smaller group.
The hull volume is still computed in the ambient group, at `j h * n * k`. -/
def positionLieIntegral (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {L : Type l} [MulAction G L] {B : Type b} [LieRing B] [LieAlgebra F B] [MulAction H B]
    {I : Type a} [Finite I] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : H →ₜ* G) (K : Subgroup G) (x : L) (b : B)
    (hj : stabilizer G x = (stabilizer H b).map j.toMonoidHom)
    [MeasurableSpace (LeftQuotient (stabilizer H b))] (n : G) (dg : Measure G)
    (dT : Measure (LeftQuotient (stabilizer H b))) (dv : Measure V) [dv.IsAddHaarMeasure]
    (Y : LeftQuotient (stabilizer G x) → I → V) (f' : B → ℂ) : ℂ :=
  (lieDiscriminantFactor F b : ℂ) * ∫ k in (K : Set G),
    arthurIntegral dT dv (fun q => Y (positionMap j hj n (q, k))) (orbitFunction H b f') ∂dg

/-- Weighted Lie localization once support, discriminant comparison and the
pullback of the test on each contributing position have been established. -/
def PositionLieStatement : Prop :=
  ∀ (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {L : Type l} [LieRing L] [LieAlgebra F L] [MulAction G L]
    {B : Type b} [LieRing B] [LieAlgebra F B] [MulAction H B]
    {I : Type a} [Finite I] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : H →ₜ* G), IsClosedEmbedding j →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] (K : Subgroup G),
      IsOpen (K : Set G) → IsCompact (K : Set G) →
    ∀ (x : L) (b : B), IsClosed (stabilizer H b : Set H) →
    ∀ (hj : stabilizer G x = (stabilizer H b).map j.toMonoidHom)
      [MeasurableSpace (stabilizer G x)] [BorelSpace (stabilizer G x)]
      [MeasurableSpace (stabilizer H b)] [BorelSpace (stabilizer H b)]
      (ds : Measure (stabilizer G x)) [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
      (dt : Measure (stabilizer H b)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant],
      ds.map Subtype.val = dt.map (fun t : stabilizer H b => j t.val) →
    ∀ [MeasurableSpace (LeftQuotient (stabilizer G x))] [BorelSpace (LeftQuotient (stabilizer G x))]
      [MeasurableSpace (LeftQuotient (stabilizer H b))] [BorelSpace (LeftQuotient (stabilizer H b))]
      (dS : Measure (LeftQuotient (stabilizer G x))) (dT : Measure (LeftQuotient (stabilizer H b))),
      IsCompatible (stabilizer G x) dg ds dS → IsCompatible (stabilizer H b) dh dt dT →
    ∀ (dv : Measure V) [dv.IsAddHaarMeasure] (Y : LeftQuotient (stabilizer G x) → I → V)
      (f : L → ℂ) {P : Type t} [Fintype P] (n : P → G) (f' : P → B → ℂ) (c : ℝ),
      lieDiscriminantFactor F x = c * lieDiscriminantFactor F b →
      Pairwise (fun i l => Disjoint (positionPiece j.toMonoidHom K (n i))
        (positionPiece j.toMonoidHom K (n l))) →
      (∀ g : G, f (g⁻¹ • x) ≠ 0 → ∃ i, g ∈ positionPiece j.toMonoidHom K (n i)) →
      (∀ i (h : H), ∀ k ∈ K, f ((j h * n i * k)⁻¹ • x) = f' i (h⁻¹ • b)) →
      Measurable (arthurIntegrand dv Y (orbitFunction G x f)) →
      Integrable (arthurIntegrand dv Y (orbitFunction G x f)) dS →
      (∀ i, Integrable (fun p : LeftQuotient (stabilizer H b) × G =>
        (arthurWeight dv (Y (positionMap j hj (n i) p)) : ℂ) * orbitFunction H b (f' i) p.1)
          (dT.prod (dg.restrict K))) ∧
      weightedLieIntegral F G x dS dv Y f =
        ∑ i, (c / positionMass j.toMonoidHom K (n i) dh) •
          positionLieIntegral F j K x b hj (n i) dg dT dv Y (f' i)

end Langlands.Endoscopy.Weighted
