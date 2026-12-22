import Langlands.Endoscopy.Weighted.RaoPresentation
import Langlands.Endoscopy.Weighted.RaoCovariance

/-! # Realizing the moving chart by a Levi orbit and a compact average -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m u v w z

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance : MeasurableSpace F := borel F

/-- Replace the compact parameter and its measure. The test on this new
space is set to zero here and is specified by `RaoModel.chart` at use. -/
def RaoData.withCompact {I : Type} [Fintype I] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    (U : RaoData.{t,m} R) {K : Type m} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk] :
    RaoData.{t,m} R :=
  { U with Y := K, tY := inferInstance, cY := inferInstance, mY := inferInstance,
           oY := inferInstance, dy := dk, fy := inferInstance, h := 0,
           smooth := IsLocallyConstant.zero, compact := HasCompactSupport.zero }

/-- Realize a density model for a central shift using the matrix criterion
on the Levi, with the compact variables in product order. -/
def RaoRealizationStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    [IsTopologicalGroup (rationalPoints R.G)] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    (D : ParabolicMeasures B C A H) [D.dm.IsMulRightInvariant]
    (U : RaoData.{t,max u w} R) (P : MovingOrbit F I B H) (p : Y), A = C.centralizer p →
    ∀ (Q L : Subgroup M) (hQ : IsClosed (Q : Set M)) (hL : IsCompact (L : Set M))
      (dl : Measure L) [dl.IsHaarMeasure], (∀ g : M, ∃ q ∈ Q, ∃ l ∈ L, q * l = g) →
    (∀ l : L, D.P.i l.val ∈ D.P.K) →
    (∀ (l : L) (n : D.P.U), (D.P.i l.val)⁻¹ * n.val * D.P.i l.val ∈ D.P.U) →
    ∀ (ξ : (U.α → F) → Y), (∀ x ∈ U.O, ∃ g : M, C.conj g p = ξ x) →
    RaoLinearAction C Q hQ U.O U.P ξ →
    ∀ (j : rationalPoints R.G →* G) (o : X), IsClosedEmbedding j →
    (∀ g, B.left (j g) o = B.right o (j g)) →
    (∀ x, D.P.j (ξ x) = B.right o (j (U.ξ x).val)) →
    (∀ (b : Torus F I) (g : M), Commute (D.P.i g) (j (R.a b).val)) →
    ∀ (s : RationalPoint.unipotent R.χ → D.P.U),
    MeasurePreserving s U.du D.P.du → (∀ n, (s n).val = j n.val) →
    ∀ (d : ℂ), (∀ᶠ b in 𝓝[positions F S] 1,
      P.p b = B.left (j (R.a b).val) (D.P.j p) ∧ P.δ b = d * R.factor b) →
    D.P.U ≤ P.ω.ker → IsLocallyConstant P.ω → (∀ g, ‖(P.ω g : ℂ)‖ = 1) →
    IsLocallyConstant P.f → HasCompactSupport P.f →
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
    letI : CompactSpace D.P.K := isCompact_iff_compactSpace.mp D.P.compact
    letI : SecondCountableTopology L := inferInstanceAs (SecondCountableTopology (L : Set M))
    letI : BorelSpace L := inferInstanceAs (BorelSpace (L : Set M))
    letI : BorelSpace D.P.K := inferInstanceAs (BorelSpace (D.P.K : Set G))
    ∃ c : ℝ, 0 < c ∧
      let U' := U.withCompact ((c.toNNReal • dl).prod D.P.dk)
      ∃ (V : LeviAverage D U'.dy U'.ν U'.du) (Z : RaoModel U' P V),
        Z.j = j ∧ Z.origin = o ∧ Z.base = D.P.j p ∧ Z.c = d ∧
        (∀ y, (V.l y).val = y.1.val) ∧ V.k = Prod.snd ∧ V.s = s ∧
        Measurable V.r ∧ ∀ᵐ x ∂U.ν, C.conj (V.r x) p = ξ x

end Langlands.Endoscopy.Weighted.Unramified
