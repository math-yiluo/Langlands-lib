import Langlands.Stabilization.Spectral.AdelicLeviComparison
import Langlands.Stabilization.Spectral.SpectralTriplets
import Langlands.Stabilization.Local.WeightedCharacters.QuasiAutomorphic
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.Rational.LeviSubgroup
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Proper Levi terms of the adelic spectral comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.TraceFormula.TwistedDiscrete Langlands.Shimura.LevelHecke

namespace Langlands.Stabilization.Spectral

open Local.WeightedCharacters Descent

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]

/-- A proper rational Levi with a compatible parabolic in the charts at
rational origins, and restriction of the adelic twisting character. -/
structure ProperLeviMap (D : AdelicTwist F G) (E : AdelicTwist F M) where
  reductive : IsConnectedReductive G
  finiteOrder : FiniteGeometricOuterOrder D.theta.asIso
  leviOrder : FiniteGeometricOuterOrder E.theta.asIso
  P : GroupScheme (Spec (CommRingCat.of F))
  incl : P ⟶ G
  levi : M ⟶ P
  parabolic : IsParabolicSubgroup incl
  proper : ¬ IsIso incl
  rational : IsRationalLeviSubgroup levi
  z : rationalPoints G
  preserves : ∃ α : P ≅ P, α.hom ≫ incl = incl ≫ (adjointAt D.theta.asIso z).hom
  twist : E.theta.asIso.hom ≫ levi ≫ incl = (levi ≫ incl) ≫ (adjointAt D.theta.asIso z).hom
  character : ∀ x, E.omega x = D.omega (AdelicGroupPoints.map F M G (levi ≫ incl) x)

attribute [local instance] SphericalModel.affine SphericalModel.finiteType
  SphericalModel.normA SphericalModel.innerA SphericalModel.finiteA

/-- A proper Levi at the given set of places. The spherical system supplies
the allowed infinitesimal characters and the quasi-automorphic outside labels.
`properOnly` distinguishes the subtraction of X.5.8 from the full X.5.11 sum. -/
structure AdelicProperLevi (D : AdelicTwist F G) (V : Finset (FinitePlace F))
    (W : Type) [Group W] [TopologicalSpace W] (properOnly : Bool) where
  Fr : Outside V → W
  groups : Type
  system : SphericalSystem.{0,0,0,0,0} Fr groups
  i : groups
  [affineHom : IsAffineHom (system.model i).G.X.hom]
  twist : AdelicTwist F (system.model i).G
  embedding : ProperLeviMap D twist
  dim : twist.dim = (system.model i).dim
  theta : ∀ x, TraceFormula.AdelicGroupAutomorphism.adelicAut F twist.theta x =
    (system.model i).B.θ x
  omega : twist.omega = (system.model i).B.ω
  levels : AdelicLevels F (system.model i).G
  places : levels.L = (system.model i).levels
  ram : Finset (FinitePlace F)
  admissible : ram ⊆ V
  index : Type w
  spectrum : AdelicSpectrum.{v,w} twist levels ram index
  family : AdelicEndoscopicFamily.{v,w,v',w',u} spectrum
  dual : HEq family.L (system.model i).R
  cocycle : HEq family.a (system.model i).b
  exhausts : family.Exhausts properOnly
  norms : AdelicSpectralNorms twist
  d : index → ℂ
  discrete : spectrum.IsSemiFinite norms d
  inputs : family.Inputs norms
  weyl : ℕ
  positive : 0 < weyl

attribute [instance] AdelicProperLevi.affineHom

variable {D : AdelicTwist F G} {V : Finset (FinitePlace F)}
  {W : Type} [Group W] [TopologicalSpace W] {t : Bool}

namespace AdelicProperLevi

variable (P : AdelicProperLevi.{v,w,v',w',u} D V W t)

abbrev model := P.system.model P.i

/-- The allowed infinitesimal character and the Satake values of a
quasi-automorphic family on every double coset outside the level. -/
def allowed (ν : CanonicalInfinitesimalCharacter F P.model.G P.twist.smooth)
    (c : P.levels.Character V) : Prop :=
  (∃ ν' ∈ P.model.infinitesimal, HEq ν ν') ∧
    ∃ x, QuasiAutomorphic P.system P.i x ∧
      ∀ g : awayPoints F P.model.G V, c (doubleCoset (P.levels.away V) g) = P.model.satake x g.val

abbrev Label := {l : CanonicalInfinitesimalCharacter F P.model.G P.twist.smooth ×
    P.levels.Character V // P.allowed l.1 l.2}

def projected (l : P.Label) : P.index → ℂ := P.spectrum.part P.d V l.val.1 l.val.2

/-- X.5.10 at this proper Levi and set of places. -/
def SpectralInduction : Prop := t = false ∧ ∀ l : P.Label,
  P.projected l = P.family.atPair V l.val.1 l.val.2

/-- The extra identity Levi series occurs only in the proper subtraction. -/
abbrev Extra (properOnly : Bool) := {_x : Unit // properOnly = true}

abbrev Entry := ↥(P.family.E V) ⊕ Extra t

def coefficient : P.Entry → ℂ
  | .inl j => P.family.weight j.val
  | .inr _ => 1

/-- The extra series already uses the target pair, so has just one input there. -/
def Source : P.Entry → Type
  | .inl j => (P.family.source j.val).Pair V
  | .inr _ => Unit

/-- Identify the Levi data in the series. The correction for the identity Levi
datum in X.5.8 has only nonidentity parameters and proper ambient groups. -/
def Identifies (s : P.Entry → LeviSeries F W) : Prop :=
  (∀ j : ↥(P.family.E V), HEq (s (.inl j)).E (P.family.datum j.val).datum) ∧
  ∀ x : Extra t, let a := s (.inr x)
    HEq a.R P.family.L ∧ a.E.dual = a.R.dual ∧
    (∀ z : a.Fixed, z.val ≠ 1) ∧ ∀ y, (a.D y).dual ≠ a.L.dual

/-- Values at a single ambient test. Each parameter contributes the stable
weighted character for the corresponding ambient endoscopic group. -/
structure Values (s : P.Entry → LeviSeries F W) where
  invariant : P.Label → LeviCharacter P.spectrum V
  source : ∀ j : ↥(P.family.E V), (s (.inl j)).Parameter → (P.family.source j.val).Pair V → ℂ
  extra : ∀ x : Extra t, (s (.inr x)).Parameter → P.Label → ℂ

namespace Values

variable {P} {s : P.Entry → LeviSeries F W} (C : P.Values s)

/-- Input for triplet descent, grouped by target label. -/
def terms : ∀ a : P.Entry, (s a).Parameter → P.Label → P.Source a → ℂ
  | .inl j, y, l, p => (P.family.source j.val).restrictValues l.val.1 l.val.2 (C.source j y) p
  | .inr x, y, l, _ => C.extra x y l

/-- Endoscopic weighted character of one stable source part, X.4.9 (3). -/
def endoscopic (j : P.family.J) (p : (P.family.source j).Pair V) : ℂ :=
  if h : j ∈ P.family.E V then
    centralSum (s (.inl ⟨j, h⟩)) (fun y => C.source ⟨j, h⟩ y p)
  else 0

/-- The endoscopic sum for this Levi after descent. -/
def contribution (l : P.Label) : ℂ :=
  ∑ a : P.Entry, P.coefficient a * ∑' p, centralSum (s a) (fun y => C.terms a y l p)

def ordinary (l : P.Label) : ℂ := (C.invariant l).eval (P.projected l)

/-- X.4.9 on the individual source pairs relevant for the target label. -/
def Comparison : Prop := ∀ l : P.Label,
  (C.invariant l).Compares P.family l.val.1 l.val.2 C.endoscopic

end Values
end AdelicProperLevi
end Langlands.Stabilization.Spectral
