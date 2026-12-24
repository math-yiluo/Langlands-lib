import Langlands.Stabilization.Local.WeightedCharacters.GlobalTransfer
import Langlands.Stabilization.Spectral.AdelicProperLevi

/-! # Global transfer on the spectral labels of a proper adelic Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.WeightedCharacters

open Spectral Descent Coefficient GlobalWeights Finset

universe v w v' w' u m n

/-- One test and one pair of parameters for X.4.9, with the data for the
relevant case of global transfer on the common imaginary quotients. -/
structure TransferIntegral where
  Z : Type
  [comm : CommGroup Z]
  T : Subgroup Z
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  Λ : Type
  [levis : Fintype Λ]
  C : GlobalParameter.{0,0,0,0,0}
  S : UnramifiedSystem T E Λ
  P : CentreTranslates C.W
  A : Tests.{m,n}
  f : A.Q
  D : GlobalExpansion.{m,n,0,0,0,0,0,0,0,0} S P A
  X : ParameterImage C P.M
  O : GlobalWeights.{0,0,0,0,0,0,0} X.target S
  B : StableWeights.{0,0,0,0,0,0,0} C S O.I
  measure : ∀ l, Measure (Relative S l)
  R : ∀ l, Relative S l → InducedRow.{m,n,0} A
  compatible : S.Compatible
  blocks : O.Matches B measure
  converges : D.Converges B O.tree measure
  lower : ∀ l z, LowerCoordinates P.M (D.L l z) ((S.A l).relIndex ((S.D l z.val).subgroupOf T))
  upper : ∀ l z, ∀ᵐ h ∂measure l, Nonempty (UpperTransfer.{m,n,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}
    (fun j : ↥(D.upper l z) => (P.G j.val).weight (D.L l z))
    (fun f j => D.row l z h f j.val) (R l h).invariant)

attribute [instance] TransferIntegral.comm TransferIntegral.norm TransferIntegral.inner
  TransferIntegral.finite TransferIntegral.meas TransferIntegral.borel TransferIntegral.levis

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : AdelicTwist F G} {V : Finset (FinitePlace F)}
    {W : Type} [Group W] [TopologicalSpace W] {t : Bool}

attribute [local instance] SphericalModel.affine SphericalModel.finiteType

namespace TransferIntegral

variable (H : TransferIntegral.{m,n})

/-- Realize the individual stable terms of the spectral central sum.
The fixed lifts outside the image may include nonelliptic parameters. -/
def StableTerms (s : LeviSeries F W) (b : s.Parameter → ℂ) : Prop :=
  HEq H.P.M.D s.E ∧ ∃ e : ↥H.P.S ↪ s.Fixed,
    (∀ j, HEq (H.P.G j).D (s.D (s.project (e j)))) ∧
    (∀ j, (H.P.G j).weight H.P.M = (iLevi (s.D (s.project (e j))) s.E : ℂ)) ∧
    (∀ j, (H.D.G j).stable H.B H.O.tree H.measure (H.D.transfer j H.f) = b (s.project (e j))) ∧
    ∀ z, z ∉ Set.range e → (iLevi (s.D (s.project z)) s.E : ℂ) * b (s.project z) = 0

/-- Identify the transferred row with the expansion in visible constituents
before integration, allowing a measure preserving change of coordinates. -/
def OrdinaryTerms {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (L : LeviCharacter S V) (a : I → ℂ) : Prop :=
  ∃ (U : Finset I) (e : H.Λ ≃ L.Λ) (q : ∀ l, Relative H.S l ≃ᵐ L.Q (e l)),
    L.active a ⊆ (U : Set I) ∧ (∀ l, MeasurePreserving (q l) (H.measure l) (L.measures (e l))) ∧
    (∀ l, ∀ᵐ h ∂H.measure l, H.O.weight l h = L.r (e l) (q l h)) ∧
    ∀ l, ∀ᵐ h ∂H.measure l, (H.R l h).invariant H.f =
      ∑ i ∈ U, a i * L.localValue i (e l) (q l h)


variable (P : AdelicProperLevi.{v,w,v',w',u} D V W t)

/-- Frobenius representatives of the source and target spherical labels,
with the target at the specified rational Levi. -/
def Labels (l : P.Label) (j : P.family.J) (p : (P.family.source j).Pair V) : Prop :=
  (∃ i x, ∃ (hx : QuasiAutomorphic P.system i x),
    H.C = { F := F, V := V, W := W, Fr := P.Fr, J := P.groups, S := P.system, i := i, c := x, quasi := hx } ∧ (P.system.model i).G = (P.family.source j).H ∧
    HEq (fun g : awayPoints F (P.family.source j).H V =>
      p.2 (doubleCoset ((P.family.source j).levels.away V) g))
      (fun g : awayPoints F (P.system.model i).G V => (P.system.model i).satake x g.val)) ∧
  ∃ x, ∃ (hx : QuasiAutomorphic P.system P.i x),
    H.X.target = { F := F, V := V, W := W, Fr := P.Fr, J := P.groups, S := P.system, i := P.i, c := x, quasi := hx } ∧
    ∀ g : awayPoints F P.model.G V, l.val.2 (doubleCoset (P.levels.away V) g) = P.model.satake x g.val

end TransferIntegral

/-- The X.4.9 comparison on the matching label pairs of a proper adelic Levi. -/
def AdelicComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : AdelicTwist F G} {V : Finset (FinitePlace F)}
    {W : Type} [Group W] [TopologicalSpace W] {t : Bool}
    (P : AdelicProperLevi.{v,w,v',w',u} D V W t) (s : P.Entry → LeviSeries F W)
    (C : P.Values s), P.Identifies s →
    (∀ (l : P.Label) (j : ↥(P.family.E V)) (p : (P.family.source j.val).Pair V),
      (P.family.source j.val).MapsTo l.val.1 l.val.2 p →
      ∃ H : TransferIntegral.{m,n}, H.Labels P l j.val p ∧
        H.StableTerms (s (.inl j)) (fun y => C.source j y p) ∧
        H.OrdinaryTerms (C.invariant l) ((P.family.source j.val).rows.coeff V p.1 p.2)) →
    C.Comparison

end Langlands.Stabilization.Local.WeightedCharacters
