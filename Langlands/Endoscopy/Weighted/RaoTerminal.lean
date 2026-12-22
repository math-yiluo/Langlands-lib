import Langlands.Endoscopy.Weighted.RaoPresentation
import Langlands.Endoscopy.Weighted.DensityGallery

/-! # The terminal height after the radical change of variables -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m u v w z

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private local instance {F : Type t} [TopologicalSpace F] : MeasurableSpace F := borel F

/-- A single bijective commutator suffices for measurable inversion
on the whole Levi orbit. -/
def ParabolicInverseStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    (D : ParabolicMeasures B C A H) (p : Y) (hp : A ≤ C.centralizer p),
    (∃ m, Function.Bijective (D.P.commutator (C.conj m p))) →
    ∃ g : LeftQuotient A × D.P.U → D.P.U, Measurable g ∧
      ∀ q, let c := D.P.commutator (cosetOrbit C p hp q)
           Function.LeftInverse (fun u => g (q,u)) c ∧ Function.RightInverse (fun u => g (q,u)) c

/-- The norm formula on the original radical gives both the comparison
on the reference region and the gallery's terminal formula. -/
def RaoMatchingStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {δ : Torus F I → ℝ≥0} (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    {U : RaoData.{t,m} R} {P : MovingOrbit F I B H} {V : LeviAverage Q.D U.dy U.ν U.du}
    (Z : RaoModel U P V) {h : Z.Regular} {W : (Z.chart h).Box}
    (J : W.data.Reference Q.D.marginal), J.f = V.marginal → Function.Surjective V.s →
    (∀ᶠ b in 𝓝[positions F S] 1, Q.D.P.j (Q.p b) = P.p b) →
    ∀ (T : HeightGallery H), T.adapted Q 0 → ∀ f : Torus F I → (U.J → F) → ℝ,
    (∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ x ∂U.ν, x ∈ W.T →
      ∀ (n : RationalPoint.unipotent R.χ) (z : U.β → F),
        f b (U.e ((x,z),radicalChange R.χ (R.a b * U.ξ x) n)) =
          T.v (Fin.last T.length) (Z.j n.val)) →
    ∃ g : Torus F I → LeftQuotient A × Q.D.P.U → ℝ, (∀ b, Measurable (g b)) ∧
      (∀ᶠ b in 𝓝[positions F S] 1, J.Matches (g b) (f b)) ∧ T.terminal Q id J.L g

def RaoTerminalStatement : Prop :=
  ParabolicInverseStatement.{u,v,w,z} ∧ RaoMatchingStatement.{t,m,u,v,w,z}

end Langlands.Endoscopy.Weighted.Unramified
