import Langlands.Stabilization.Descent.DescentOuter
import Langlands.Endoscopy.MW.MatrixCorrespondence
import Langlands.Endoscopy.MW.MatrixRoots
import Langlands.Endoscopy.MW.DiagramApproximation

/-! # The geometric relevance test and the maximal datum of MW VII.9.7 -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Ngo Global GroupScheme StableCorrespondence GeometricCoefficients
open Endoscopy.Data Endoscopy.Parameter Endoscopy.LocalDuality Endoscopy.TransferFactor
open Endoscopy.MW Endoscopy.MW.CentralFibre Endoscopy.MW.SpaceNorm
open Elliptic.QuasiSplitRealization GroupScheme.GaloisPointComparison

universe u
namespace ParticularInclusion

section Field

variable {k : Type} [Field k] [CharZero k] {W : Type} [Group W] [TopologicalSpace W]
  (A : Space k) (ρ : W →ₜ* Gal(AlgebraicClosure k/k))
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

local instance affine (B : Space k) : IsAffineHom B.group.X.hom := B.reductive.isAffineHom
local instance smooth (B : Space k) : Smooth B.group.X.hom := B.reductive.smooth
attribute [local instance] geometricAffine

/-- A matrix chart on the specified twisted space presenting the given datum literally. -/
structure Source where
  d : GaloisPinningData k (AlgebraicClosure k) A.group
  C : MatrixChart d ρ A.twist
  c : W → ComplexGL C.L.n
  datum : EndoscopicDatum C.L c
  actual : (⟨C.L, c, datum⟩ : Σ J : TwistedMatrixLGroup W, Σ b : W → ComplexGL J.n,
    EndoscopicDatum J b) = ⟨L, a, D⟩

variable {A ρ D} (B : Source A ρ D)

/-- The quasi-split realization and a matrix norm for this very extension. -/
structure Target where
  H : GroupScheme (Spec (CommRingCat.of k))
  [affineH : IsAffineHom H.X.hom]
  [finiteType : LocallyOfFiniteType H.X.hom]
  qs : IsQuasiSplit H
  d : GaloisPinningData k (AlgebraicClosure k) H
  S : MatrixRepresentation (DualGroup d) (Fin B.C.L.n)
  closed : IsClosedSubgroup S
  image : S.rationalMatrix.range = B.datum.dual
  lifts : ∀ w, ∃ g, (g, w) ∈ B.datum.group ∧
    Implements S g (dualPinnedAction (pinningDatum d) (pinningStar d (ρ w)))
  M : MatrixNorm B.C B.datum d S

attribute [instance] Target.affineH Target.finiteType

variable {B} (T : Target B)

abbrev Target.N := T.M.aligned.N.chart

/-- The contracted product with the central map induced by the norm. -/
def Target.Realizes (P : EndoscopicSpace T.N.P A.twist T.H → Prop) : Prop :=
  ∃ ξ, ∃ U : EndoscopicSpace T.N.P A.twist T.H,
    RootCentre.Restriction T.N.P T.N.Q (CommGroupScheme.groupHom T.N.ξ) ξ ∧
    U.IsInduced ξ ∧ P U

/-- With rationally pinned tori no Weyl correction is used in the torus square. -/
def Target.Strict : Prop :=
  ∀ σ t, ∃ s,
    rationalConjugate k (AlgebraicClosure k) A.group σ (T.N.sourceT t) = T.N.sourceT s ∧
    rationalConjugate k (AlgebraicClosure k) T.H σ (T.N.targetT (T.N.ξPoints t)) =
      T.N.targetT (T.N.ξPoints s)

/-- Rational pinning and a marked rational origin, before forming the endoscopic space. -/
def Source.Pinned (B : Source A ρ D) : Prop :=
  (∀ σ, IsCorrection B.d.toSplitPinning σ 1) ∧
  ∃ p : rationalPoints A.group,
    ∃ e : Origins B.d.toSplitPinning
      ((GroupScheme.baseChange (toAlgebraicClosure k)).mapIso A.twist),
      e.val = rationalExtend k (AlgebraicClosure k) A.group p

/-- An ambient chart suitable for descent of the full fixed extension. -/
def Source.Ready (B : Source A ρ D) : Prop :=
  B.Pinned ∧ ∀ w, pinningStar B.d (ρ w) = 1 → B.C.σ w = 1

end Field

attribute [local instance] affine geometricAffine

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (X : GeometricCoefficients.Triplet F)

/-- MW VI.3.1 in geometric coordinates. Local regular matches vary independently. -/
def geometric (D : X.Datum) : Prop :=
  (∃ B : Source X.space X.base.projection D.datum, ∃ T : Target B,
    T.Realizes fun U => Nonempty U.Fixed) ∧
  ∀ v : Place F, ∃ B : Source (atCompletion X.space v) (X.base.localProjection v) (D.localize v),
    ∃ T : Target B,
      letI := T.affineH
      T.Realizes (Relevant T.N)

/-- The choice of relevance predicate, leaving all other fields intact. -/
def withGeometric (A : Input F V) : Input F V := { A with relevant := geometric A.X }

/-- The ambient matrix presentation has trivial inertia coordinates off `V`. -/
def Normalized (V : Finset (Place F)) : Prop :=
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    ∀ w ∈ X.base.weilInertia v, (1, X.base.localization (.inr v) w) ∈ X.L.group

/-- The particular matrix presentations, prior to constructing any target or match. -/
def Charts (D : X.Datum) : Prop :=
  (∃ B : Source X.space X.base.projection D.datum, B.Ready) ∧
  ∀ v : Place F, ∃ B : Source (atCompletion X.space v) (X.base.localProjection v) (D.localize v),
    B.Ready

/-- The fixed extension in matrix coordinates, for the pinned element. -/
def FixedExtension (D : X.Datum) : Prop :=
  D.datum.s = X.dualTwist ∧
  ∀ (g : ComplexGL X.base.L.n) w, (g, w) ∈ D.datum.group ↔ (g, w) ∈ X.base.L.group ∧
    X.dualTwist * g = g * X.dualTwist

/-- Triviality of the ambient dual centralizer of the fixed group. -/
def Rigid (D : X.Datum) : Prop :=
  ∀ g ∈ X.L.dual, (∀ h ∈ D.datum.dual, g * h = h * g) → g = 1

end ParticularInclusion
open ParticularInclusion

/-- In the full fixed extension, choose the target pinning so that the norm
on the two tori descends without a Weyl correction. -/
def ParticularTargetStatement : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] {A : Space k} {ρ : W →ₜ* Gal(AlgebraicClosure k/k)}
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (B : Source A ρ D), B.Ready → DenseRange ρ → D.s = L.twist →
    (∀ g w, (g, w) ∈ D.group ↔ (g, w) ∈ L.group ∧ L.twist * g = g * L.twist) →
    ∃ T : Target B, T.Strict

/-- The forward inclusion and the unique index of its global equivalence class. -/
def ParticularInclusionStatement : Prop :=
  ParticularTargetStatement → MatrixRootsStatement → NormGaloisStatement.{0} →
  DiagramApproximationStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (i : S.I) (D : (S.input i).X.Datum),
    let X := (S.input i).X
    X.Particular → (S.input i).relevant = geometric X → Normalized X V →
    ParticularInclusion.Charts X D → FixedExtension X D → Rigid X D →
    (S.input i).Included D ∧ ∃! j, ((S.family i).datum j).Equivalent D

end Langlands.Stabilization.Descent
