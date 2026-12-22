import Langlands.Endoscopy.Weighted.RaoChart
import Langlands.Endoscopy.Weighted.RaoQuotient
import Langlands.Endoscopy.Weighted.DensityPiece
import Langlands.Endoscopy.Weighted.DensityMass

/-! # Unipotent coordinates on the moving orbit and its reference parabolic -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m u v w z

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {D : ParabolicMeasures B C A H}

private local instance : MeasurableSpace F := borel F

/-- The unshifted orbit, its central shift and the embedding of the
centralizer. The test and character in `U` are unused. -/
structure RaoModel (U : RaoData.{t,m} R) (P : MovingOrbit F I B H)
    (V : LeviAverage D U.dy U.ν U.du) where
  j : rationalPoints R.G →* G
  closed : IsClosedEmbedding j
  origin : X
  central : ∀ g, B.left (j g) origin = B.right origin (j g)
  radical : ∀ n : RationalPoint.unipotent R.χ, (V.s n).val = j n.val
  base : X
  fixed : H ≤ B.centralizer base
  orbit : ∀ᵐ x ∂U.ν, B.conj (D.P.i (V.r x)) base = B.right origin (j (U.ξ x).val)
  commute : ∀ b, ∀ᵐ x ∂U.ν, Commute (D.P.i (V.r x)) (j (R.a b).val)
  c : ℂ
  shift : ∀ᶠ b in 𝓝[positions F S] 1,
    P.p b = B.left (j (R.a b).val) base ∧ P.δ b = c * R.factor b
  trivial : D.P.U ≤ P.ω.ker
  continuous : Continuous V.k
  character : IsLocallyConstant P.ω
  unitary : ∀ g, ‖(P.ω g : ℂ)‖ = 1
  smooth : IsLocallyConstant P.f
  compact : HasCompactSupport P.f

namespace RaoModel
variable {U : RaoData.{t,m} R} {P : MovingOrbit F I B H}
  {V : LeviAverage D U.dy U.ν U.du} (Z : RaoModel U P V)

def i (g : rationalPoints R.G) : X := B.right Z.origin (Z.j g)

def test (p : U.Y × rationalPoints R.G) : ℂ :=
  P.f (B.conj (V.k p.1).val (Z.i p.2)) * (P.ω (V.k p.1).val : ℂ)

def coeff (x : U.α → F) : ℂ := (P.ω (D.P.i (V.r x)) : ℂ)

/-- Regularity needed to replace the two functions in the original data. -/
structure Regular : Prop where
  measurable : Measurable (coeff (P := P) (U := U) (V := V))
  bounded : ∃ b : ℝ, ∀ x, ‖coeff (P := P) (U := U) (V := V) x‖ ≤ b
  smooth : IsLocallyConstant Z.test
  compact : HasCompactSupport Z.test

/-- Use the given moving test and the values of the twisting character. -/
def chart (h : Z.Regular) : RaoData.{t,m} R :=
  { U with κ := coeff (P := P) (U := U) (V := V), measurable := h.measurable,
           bounded := h.bounded, h := Z.test, smooth := h.smooth, compact := h.compact }

end RaoModel

/-- The same unipotent and radical variables give the orbit presentation
and the map to the reference parabolic on a compact region of positive mass. -/
def RaoPresentationStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    [IsTopologicalGroup (rationalPoints R.G)] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] {X : Type v} [TopologicalSpace X]
    [T2Space X] {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {D : ParabolicMeasures B C A H} {U : RaoData.{t,m} R} {P : MovingOrbit F I B H}
    {V : LeviAverage D U.dy U.ν U.du} (Z : RaoModel U P V),
    ∃ (h : Z.Regular) (W : (Z.chart h).Box) (T : W.data.Presentation P D.r.ν)
      (J : W.data.Reference D.marginal),
      T.j = Z.j ∧ T.i = Z.i ∧ T.r = (fun x => D.P.i (V.r x)) ∧
      T.k = (fun y => (V.k y).val) ∧ T.c = Z.c ∧ J.f = V.marginal ∧ IsCompact J.L

end Langlands.Endoscopy.Weighted.Unramified
