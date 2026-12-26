import Langlands.Stabilization.Local.PadicInduction
import Langlands.Stabilization.Spectral.AdelicTraceReduction
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Global.AdelicGroupLocalPoints

/-! # Finite components and proper spectral terms in MW X.7.1 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.AdelicInduction

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Spectral Descent
open Weighted PadicInduction
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  WeightedCharacters.SphericalModel.affine WeightedCharacters.SphericalModel.finiteType

scoped instance completionChar (p : FinitePlace F) : CharZero (FiniteCompletion F p) :=
  Algebra.charZero_of_charZero F _

/-- Coordinates for the local component of the global twist. The single-place
embedding is specified on every projection of adelic points. -/
structure Component (D : AdelicTwist F G) (p : FinitePlace F) where
  X : SourceSpace (FiniteCompletion F p)
  iso : X.G ≅ (GroupScheme.baseChange (Spec.algebraMap F (FiniteCompletion F p))).obj G
  twist : X.α.hom ≫ iso.hom = iso.hom ≫
    (GroupScheme.baseChange (Spec.algebraMap F (FiniteCompletion F p))).map D.theta.asIso.hom
  single : rationalPoints X.G →* AdelicGroupPoints F G
  here : ∀ x, (AdelicGroupPoints.atPlace F G (.inr p) (single x)).left =
    (rationalPoints.map iso.hom x).left ≫ pullback.fst G.X.hom (Spec.algebraMap F (FiniteCompletion F p))
  away : ∀ q : Place F, q ≠ .inr p → ∀ x, AdelicGroupPoints.atPlace F G q (single x) = 1
  character : ∀ x, (X.D.ω x : ℂ) = (D.omega (single x) : ℂ)

/-- The map and the origin of the local Levi are obtained by scalar extension. -/
structure AtLevi (R : ProperLeviMap D E) (p : FinitePlace F) where
  ambient : Component D p
  levi : Component E p
  t : LocalTriplet ambient.X
  L : SourceLevi ambient.X levi.X
  inclusion : (L.L.levi ≫ L.L.incl) ≫ ambient.iso.hom =
    levi.iso.hom ≫ (GroupScheme.baseChange (Spec.algebraMap F (FiniteCompletion F p))).map
      (R.levi ≫ R.incl)
  origin : rationalPoints.map ambient.iso.hom L.L.z =
    baseChangeBasePoint (Spec.algebraMap F (FiniteCompletion F p)) G R.z

/-- The proper intervals of a spectral comparison use the two weighted
integrals in the same local coordinates at each regular index. -/
def ReadsRows {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] (X : SourceSpace k)
    (P : ComparisonDomain) {W : Type} [Group W] [TopologicalSpace W]
    {H : WeightedCharacters.LocalComparison.{0,0,0,0,0,0} W} (O : H.Geometry) : Prop :=
  ∀ l g, l ≤ g → g ≠ ⊤ →
    ∃ (N Y : SourceSpace k) (A : SourceLevi X N) (_ : ¬ IsIso (A.L.levi ≫ A.L.incl))
      (s : LocalTriplet N) (B : SourceLevi N Y) (C : ComparisonInputs s B),
      P C ∧ ∃ (e : (H.A g).Q ≃ₗ[ℂ] N.tests.Q) (r : ↥(O.regular l g) → B.L.regular),
      ∀ j : ↥(O.regular l g),
        O.ordinary l g j.val = (C.invariant.integral (Y.tests.eval (r j).val)).comp e.toLinearMap ∧
        O.endoscopic l g j.val =
          (C.E.integral C.stable (Y.tests.eval (r j).val)).comp e.toLinearMap

variable {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {B : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {R : ProperLeviMap D E}

/-- The finite indices of the intervals occur only at the specified level. -/
def FiniteRows (P : ComparisonDomain) (A : ∀ p : ↥V, AtLevi R p.val)
    (H : B.Intervals) : Prop :=
  (∀ p, p ∉ V → IsEmpty (H.indices (.inr p))) ∧
    ∀ p : ↥V, ∀ i, ReadsRows (A p).ambient.X P (H.orbital (.inr p.val) i)

/-- The infinite-place part needed by the proper spectral comparison. -/
def InfiniteRows (H : B.Intervals) : Prop :=
  ∀ p : InfinitePlace F, ∀ i, let O := H.orbital (.inl p) i
    ∀ l g, l ≤ g → g ≠ ⊤ → ∀ j ∈ O.regular l g, O.endoscopic l g j = O.ordinary l g j

/-- Proper part of one full expansion at level `V`. -/
abbrev Expansion (B : AdelicEndoscopicFamily.{v,w,v',w',u} S) (V : Finset (FinitePlace F)) :=
  ProperExpansion.{v,w,v',w',u} D V B.W false (fun j : ↥(B.E V) => B.weight j.val)

/-- The two geometric clauses at each finite place and X.5.10 for every
proper Levi and allowed pair of this spectral expansion. -/
def Hypotheses (P : ComparisonDomain) (A : ∀ p : ↥V, AtLevi R p.val)
    (T : Expansion B V) : Prop :=
  (∀ p, Proper (ComparisonAssertion P) (A p).ambient.X ∧
    Fixed (ComparisonAssertion P) (A p).t (A p).L) ∧
  ∀ m (l : (T.P m).Label),
    (T.P m).projected l = (T.P m).family.atPair V l.val.1 l.val.2

/-- Supply the local regular hypotheses, recover the proper geometric
comparison on the spectral intervals and cancel the proper terms. -/
def Statement : Prop :=
  PadicInduction.Statement → SourceStabilityLaws.{0} →
  AdelicProperComparisonStatement.{v,w,v',w',u} → TripletDescentStatement.{0,u,u,u,u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} (R : ProperLeviMap D E)
    {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S),
    ram ⊆ V → B.Exhausts false →
    ∀ (P : ComparisonDomain) (A : ∀ p : ↥V, AtLevi R p.val) (T : Expansion B V),
    Hypotheses P A T →
    (∀ p, Proper (RegularAssertion P) (A p).ambient.X ∧ Fixed (RegularAssertion P) (A p).t (A p).L) ∧
    T.SpectralInduction ∧
    ∀ H : B.Intervals, FiniteRows P A H → InfiniteRows H →
      H.GeometricInduction ∧ ((H.GeometricInduction → T.LocalComparison) →
        (∀ m, Summable (T.C m).ordinary) ∧
        T.invariant = ∑ j : ↥(B.E V), B.weight j.val * T.endoscopic j)

end Langlands.Stabilization.Local.AdelicInduction
