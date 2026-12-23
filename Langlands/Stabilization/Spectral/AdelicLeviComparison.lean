import Langlands.Stabilization.Spectral.AdelicWeightedTransfer
import Langlands.Stabilization.Spectral.AdelicDiscreteDecomposition

/-! # The first two terms of the proper Levi comparison -/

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

/-- A family of weighted characters on the individual constituents, at one
ambient test and outside label. A common type bound applies whenever the
weighted value is nonzero. -/
structure LeviCharacter (S : AdelicSpectrum.{v,w} D K ram I) (V : Finset (FinitePlace F)) where
  types : TestTypes (K.displayed D V)
  Λ : Type
  [finite : Fintype Λ]
  Q : Λ → Type
  [measurable : ∀ l, MeasurableSpace (Q l)]
  measures : ∀ l, Measure (Q l)
  r : ∀ l, Q l → ℂ
  localValue : I → ∀ l, Q l → ℂ
  convergence : ∀ i, GlobalWeightedCharacter.Converges measures r (localValue i)
  visible : ∀ i, GlobalWeightedCharacter.value measures r (localValue i) ≠ 0 →
    (S.rep i).TraceOnTypes (K.displayed D V).subtype types

attribute [instance] LeviCharacter.finite LeviCharacter.measurable

namespace LeviCharacter

variable (W : LeviCharacter S V)

def value (i : I) : ℂ := GlobalWeightedCharacter.value W.measures W.r (W.localValue i)

def eval (a : I → ℂ) : ℂ := ∑' i, W.value i * a i

/-- Indices contributing to the evaluation of `a` on this test. -/
def active (a : I → ℂ) : Set I := {i | W.value i ≠ 0 ∧ a i ≠ 0}

variable (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)

/-- Target indices needed by at least one matching source row at this level. -/
def transferred (ν : Inf) (c : K.Character V) : Set I :=
  {i | ∃ j ∈ B.E V, ∃ p : (B.source j).Pair V, (B.source j).MapsTo ν c p ∧
    i ∈ W.active ((B.source j).rows.coeff V p.1 p.2)}

/-- Individual X.4.9 comparisons evaluated without a prior truncation. -/
def Compares (ν : Inf) (c : K.Character V) (e : ∀ j, (B.source j).Pair V → ℂ) : Prop :=
  ∀ j ∈ B.E V, ∀ p, (B.source j).MapsTo ν c p →
    e j p = W.eval ((B.source j).rows.coeff V p.1 p.2)

end LeviCharacter

set_option maxHeartbeats 1100000 in
/-- Finiteness and summation at one pair of Levi labels, with both uses of
the resulting evaluation formula in X.5.8 and X.5.11. -/
def AdelicLeviComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (N : AdelicSpectralNorms D) (d : I → ℂ), B.Inputs N → S.IsSemiFinite N d →
    ∀ V, ram ⊆ V → ∀ ν (c : K.Character V) (W : LeviCharacter S V)
      (e : ∀ j, (B.source j).Pair V → ℂ), W.Compares B ν c e →
      (W.active (S.part d V ν c)).Finite ∧ (W.transferred B ν c).Finite ∧
      (W.active (B.atPair V ν c)).Finite ∧
      (∀ j ∈ B.E V, (Function.support ((B.source j).restrictValues ν c (e j))).Finite) ∧
      B.weightedEndoscopic ν c e = W.eval (B.atPair V ν c) ∧
      (∀ A, B.Exhausts true →
        let b := S.part (B.stableCoefficients A d) V ν c
        (W.active b).Finite ∧
        W.eval (S.part d V ν c) - B.weightedEndoscopic ν c e = W.eval b) ∧
      (S.part d V ν c = B.atPair V ν c →
        W.eval (S.part d V ν c) = B.weightedEndoscopic ν c e)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.AdelicLeviComparisonStatement
