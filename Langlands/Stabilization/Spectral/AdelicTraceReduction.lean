import Langlands.Stabilization.Spectral.AdelicProperComparison
import Langlands.Stabilization.Local.WeightedCharacters.TraceTransfer

/-! # Reduction of the trace difference to the discrete terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

open Local.WeightedCharacters Descent

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)

namespace AdelicEndoscopicFamily

/-- Local comparison intervals for the proper geometric induction of X.3.5. -/
structure Intervals where
  indices : Place F → Type u
  space : ∀ p, indices p → LocalComparison.{0,0,0,0,0,0} (B.localW p)
  orbital : ∀ p i, (space p i).Geometry

/-- Equality of the weighted orbital integrals inside each proper Levi.
These are the proper geometric hypotheses used in X.4.5(ii). -/
def Intervals.GeometricInduction {B : AdelicEndoscopicFamily.{v,w,v',w',u} S}
    (H : B.Intervals) : Prop :=
  ∀ p i, let O := H.orbital p i
    ∀ l g, l ≤ g → g ≠ ⊤ → ∀ j ∈ O.regular l g, O.endoscopic l g j = O.ordinary l g j

/-- Spectral expansions of the invariant and stable trace formulas on
matching tests. `t` selects the proper family or the full family. -/
structure TraceExpansion (t : Bool) (disc : D.Test → ℂ) (V : Finset (FinitePlace F))
    (f : D.Test) where
  g : ∀ j : ↥(B.E V), (B.source j.val).twist.Test
  matchesAt : ∀ j, (B.source j.val).tests.IsMatch V f (g j)
  invariant : D.Test → ℂ
  stable : ∀ j : ↥(B.E V), (B.source j.val).twist.Test → ℂ
  proper : ProperExpansion.{v,w,v',w',u} D V B.W t (fun j : ↥(B.E V) => B.weight j.val)
  invariant_eq : invariant f = disc f + proper.invariant
  stable_eq : ∀ j, let P := B.source j.val
    stable j (g j) = P.spectrum.trace P.stable (g j) + proper.endoscopic j

namespace TraceExpansion

variable {B} {t : Bool} {disc : D.Test → ℂ} {V : Finset (FinitePlace F)} {f : D.Test}
  (E : B.TraceExpansion t disc V f)

def difference : ℂ :=
  E.invariant f - ∑ j : ↥(B.E V), B.weight j.val * E.stable j (E.g j)

def discreteDifference : ℂ :=
  disc f - ∑ j : ↥(B.E V), B.weight j.val *
    (B.source j.val).spectrum.trace (B.source j.val).stable (E.g j)

/-- The needed conclusions of X.4.9 under the local geometric hypothesis. -/
def WeightedTransfer (H : B.Intervals) : Prop :=
  H.GeometricInduction → E.proper.LocalComparison

end TraceExpansion
end AdelicEndoscopicFamily

/-- X.5.11 and the parallel comparison on null tests in X.5.8. The final
expression is independent of the finite set and the chosen matching tests. -/
def AdelicTraceReductionStatement : Prop :=
  TripletDescentStatement.{0,u,u,u,u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (N : AdelicSpectralNorms D), B.Inputs N →
    ∀ (H : B.Intervals), H.GeometricInduction →
    ∀ {t : Bool}, B.Exhausts t → ∀ (disc : D.Test → ℂ) (V : Finset (FinitePlace F)),
    ram ⊆ V → ∀ f : D.Test, IsUnitOff K.L V f.val →
    ∀ E : B.TraceExpansion t disc V f, E.WeightedTransfer H →
      (E.proper.Inner ∨ E.proper.SpectralInduction) →
      E.difference = E.discreteDifference ∧ E.discreteDifference = disc f - B.distribution f

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.AdelicTraceReductionStatement
