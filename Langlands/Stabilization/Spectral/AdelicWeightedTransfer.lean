import Langlands.Stabilization.Spectral.AdelicStableDiscrete
import Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter

/-! # Weighted characters on transfers at a pair of Levi labels -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {V : Finset (FinitePlace F)}

local notation "Inf" => CanonicalInfinitesimalCharacter F G D.smooth

/-- Weighted character at fixed test and Levi labels, on the finite set of
constituents needed for the evaluation. The normalizing factors depend on
the outside label. The evaluated local invariant characters depend on `i`. -/
structure LeviEvaluation (S : AdelicSpectrum.{v,w} D K ram I) (V : Finset (FinitePlace F)) where
  types : TestTypes (K.displayed D V)
  active : Finset I
  visible : ∀ i ∈ active, (S.rep i).TraceOnTypes (K.displayed D V).subtype types
  Λ : Type
  [finite : Fintype Λ]
  Q : Λ → Type
  [measurable : ∀ l, MeasurableSpace (Q l)]
  measures : ∀ l, Measure (Q l)
  r : ∀ l, Q l → ℂ
  localValue : I → ∀ l, Q l → ℂ
  convergence : ∀ i ∈ active, GlobalWeightedCharacter.Converges measures r (localValue i)

attribute [instance] LeviEvaluation.finite LeviEvaluation.measurable

/-- Extend the ordered sum of quotient integrals by linearity in the finite
list of coefficients used on the given test. -/
def LeviEvaluation.eval (L : LeviEvaluation S V) : (I → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i ∈ L.active, GlobalWeightedCharacter.value L.measures L.r (L.localValue i) •
    (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ)

namespace DiscreteSource

variable (P : DiscreteSource.{v,w,v',w'} S)

/-- Source labels at the same set of places as the target. -/
abbrev Pair (V : Finset (FinitePlace F)) :=
  CanonicalInfinitesimalCharacter F P.H P.twist.smooth × P.levels.Character V

/-- Simultaneous transfer of both labels. -/
def MapsTo (ν : Inf) (c : K.Character V) (p : P.Pair V) : Prop :=
  P.rows.center.Related p.1 ν ∧ SphericalTransfer P.rows.satake p.2 c

/-- Restrict the endoscopic weighted character values to the fibre over `(ν,c)`. -/
def restrictValues (ν : Inf) (c : K.Character V) (e : P.Pair V → ℂ) (p : P.Pair V) : ℂ :=
  if P.MapsTo ν c p then e p else 0

end DiscreteSource

namespace AdelicEndoscopicFamily

variable (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)

/-- X.4.9 on single stable source pairs lying above a target label. The values
`e` are the endoscopic weighted characters on those stable parts. -/
def WeightedComparison (ν : Inf) (c : K.Character V) (L : LeviEvaluation S V)
    (e : ∀ j, (B.source j).Pair V → ℂ) : Prop :=
  ∀ j ∈ B.E V, ∀ p, (B.source j).MapsTo ν c p →
    e j p = L.eval ((B.source j).rows.coeff V p.1 p.2)

/-- Term (2), before subtraction, in the proper Levi comparison on p. 1217. -/
def weightedEndoscopic (ν : Inf) (c : K.Character V)
    (e : ∀ j, (B.source j).Pair V → ℂ) : ℂ :=
  ∑ j ∈ B.E V, B.weight j * ∑' p, (B.source j).restrictValues ν c (e j) p

end AdelicEndoscopicFamily

set_option maxHeartbeats 800000 in
/-- Sum the comparisons on individual source pairs with the correct
coefficients. Each contributing fibre has finite support on the given test. -/
def AdelicWeightedTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (N : AdelicSpectralNorms D), B.Inputs N →
    ∀ V, ram ⊆ V → ∀ ν (c : K.Character V) (L : LeviEvaluation S V)
      (e : ∀ j, (B.source j).Pair V → ℂ), B.WeightedComparison ν c L e →
      (∀ j ∈ B.E V, let P := B.source j
        (Function.support (P.restrictValues ν c (e j))).Finite ∧
        HasSum (P.restrictValues ν c (e j)) (L.eval (P.transferredPart V ν c))) ∧
      B.weightedEndoscopic ν c e = L.eval (B.atPair V ν c)

end Langlands.Stabilization.Spectral
