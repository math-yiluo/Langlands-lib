import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Spectral.AdelicLeviComparison

/-! # Trace evaluation of the endoscopic coefficients at a pair of labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Shimura.LevelHecke

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}

/-- The test class on p. 1218. The extra displayed factors are spherical. -/
def SphericalTest (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (f : D.Test) : Prop :=
  (∃ W, V ⊆ W ∧ IsUnitOff K.L W f.val) ∧
  ∀ x ∈ CanonicalSelectedTrace.outside (G := G) K.L V, ∀ y,
    f.val (x * y) = f.val y ∧ f.val (y * x) = f.val y

/-- A finite sum of insertions from the spherical algebra, on the
characters of all constituents unramified outside `V`. -/
def AdelicSpectrum.HeckeSum (S : AdelicSpectrum.{v,w} D K ram I) (V : Finset (FinitePlace F))
    (f : D.Test) {n : ℕ} (a : Fin n → D.Test)
    (b : Fin n → LevelHeckeAlgebra ℂ (K.away V).subgroup) : Prop :=
  ∀ i (c : K.Character V), (S.rep i).HasSphericalLabel K V c →
    (S.rep i).character f = ∑ k, c (b k) * (S.rep i).character (a k)

namespace DiscreteSource

variable (P : DiscreteSource.{v,w,v',w'} S)

/-- Matching at a larger level via a finite sum of matched tests at `V`
with corresponding spherical insertions as in X.5.6. -/
def SphericalMatch (V : Finset (FinitePlace F)) (f : D.Test) (g : P.twist.Test) : Prop :=
  P.tests.IsMatch V f g ∨
    (∃ W, V ⊆ W ∧ P.tests.IsMatch W f g) ∧ SphericalTest K V f ∧ SphericalTest P.levels V g ∧
    ∃ (n : ℕ) (a : Fin n → D.Test) (a' : Fin n → P.twist.Test)
      (b : Fin n → LevelHeckeAlgebra ℂ (K.away V).subgroup)
      (b' : Fin n → LevelHeckeAlgebra ℂ (P.levels.away V).subgroup),
      (∀ k, P.tests.IsMatch V (a k) (a' k)) ∧ S.HeckeSum V f a b ∧
      P.spectrum.HeckeSum V g a' b' ∧
      ∀ k c' c, SphericalTransfer P.rows.satake c' c → c (b k) = c' (b' k)

end DiscreteSource

namespace AdelicEndoscopicFamily

variable (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)

/-- A matching test on each relevant unramified datum. -/
abbrev Matches (V : Finset (FinitePlace F)) := ∀ j : ↥(B.E V), (B.source j.val).twist.Test

def MatchesTest (V : Finset (FinitePlace F)) (f : D.Test) (g : B.Matches V) : Prop :=
  ∀ j, (B.source j.val).SphericalMatch V f (g j)

/-- The spherical fundamental lemma and factorization on the test spaces,
expressed as existence of compatible transfers. -/
def SphericalLifts : Prop := ∀ V, ram ⊆ V → ∀ f : D.Test, SphericalTest K V f →
  ∃ g : B.Matches V, B.MatchesTest V f g

def sourceTrace {V : Finset (FinitePlace F)} (g : B.Matches V) (j : B.J)
    (p : (B.source j).Pair V) : ℂ :=
  if hj : j ∈ B.E V then
    let P := B.source j
    P.spectrum.trace (P.spectrum.part P.stable V p.1 p.2) (g ⟨j,hj⟩)
  else 0

/-- The right side of X.5.9 (1) evaluated on the transferred tests. -/
def pairTrace {V : Finset (FinitePlace F)} (g : B.Matches V)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V) : ℂ :=
  B.weightedEndoscopic ν c (B.sourceTrace g)

end AdelicEndoscopicFamily

/-- Explicit trace evaluation, including finiteness of the contributing
source pairs and independence of the matching presentations. -/
def AdelicPairTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (N : AdelicSpectralNorms D), B.Inputs N → ∀ V, ram ⊆ V → ∀ f : D.Test,
    (IsUnitOff K.L V f.val → ∃ g : B.Matches V, B.MatchesTest V f g) ∧
    ∀ g : B.Matches V, B.MatchesTest V f g → ∀ ν c,
      (∀ j ∈ B.E V, (Function.support
        ((B.source j).restrictValues ν c (B.sourceTrace g j))).Finite) ∧
      S.trace (B.atPair V ν c) f = B.pairTrace g ν c

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.AdelicPairTraceStatement
