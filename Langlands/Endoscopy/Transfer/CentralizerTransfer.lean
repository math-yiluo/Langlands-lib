import Langlands.Endoscopy.Transfer.SemisimpleDescent
import Langlands.Endoscopy.LieTrace.OrdinaryImplication
import Langlands.Endoscopy.LieTrace.NonstandardImplication

/-! # Descent through ordinary and nonstandard Lie algebra transfers -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Centralizer
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Weighted Weighted.RationalLie
open Nonstandard LieKernel
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe z w

section
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (I : Type)

/-- Lie algebra data on a single ordinary endoscopic branch of descent. -/
structure Ordinary where
  G : GroupScheme (Spec (CommRingCat.of F))
  S : GroupScheme (Spec (CommRingCat.of F))
  H : GroupScheme (Spec (CommRingCat.of F))
  [ga : IsAffineHom G.X.hom]
  [sa : IsAffineHom S.X.hom]
  [ha : IsAffineHom H.X.hom]
  [gt : LocallyOfFiniteType G.X.hom]
  [st : LocallyOfFiniteType S.X.hom]
  [ht : LocallyOfFiniteType H.X.hom]
  ψ : UnitaryAdditiveCharacter F
  C : LieTrace.OrdinaryContext (AlgebraicClosure F) G S H
  D : OrdinaryData G H
  P : Kernel G ψ
  R : Kernel S ψ
  Q : Kernel H ψ
  geometry : LieTrace.OrdinaryGeometry C D
  measures : C.Compatible P R Q
  comparison : OrdinaryComparison (AlgebraicClosure F) D P Q
  y : I → Space H
  regular : ∀ i, y i ∈ D.rows
  source : ∀ i, Orbits G {x | D.image (y i) x}
  target : ∀ i, Orbits H (LieKernel.stable H (AlgebraicClosure F) (y i))

attribute [instance] Ordinary.ga Ordinary.sa Ordinary.ha Ordinary.gt Ordinary.st Ordinary.ht

/-- The nonstandard pair is ordered with the final centralizer on the left. -/
structure Pair where
  A : DiagramPinned F (AlgebraicClosure F)
  B : DiagramPinned F (AlgebraicClosure F)
  T : LeviTriple A B
  ψ : UnitaryAdditiveCharacter F
  P : Kernel A.group ψ
  Q : Kernel B.group ψ
  measures : NonstandardCompatible T P Q
  comparison : NonstandardComparison T P Q
  x : I → ToralPoint A.datum (AlgebraicClosure F)
  regular : ∀ i, ToralRegular (x i)
  left : ∀ i, Orbits A.group (stableToralClass A.pin (x i))
  right : ∀ i, Orbits B.group (stableToralClass B.pin (T.lieMap (x i)))
  rationalLeft : ∀ i, (stableToralClass A.pin (x i)).Nonempty
  rationalRight : ∀ i, (stableToralClass B.pin (T.lieMap (x i))).Nonempty

/-- Coordinates of the center, evaluated on the same rows as the Lie orbital integrals. -/
structure Center where
  Z : Type
  [top : TopologicalSpace Z]
  value : I → Z

attribute [instance] Center.top

variable {F I}

def Center.pull (Z : Center I) (f : SchwartzBruhat Z.Z) : I → ℂ := fun i => f (Z.value i)

def Ordinary.matching (O : Ordinary F I) (f : SchwartzBruhat (Space O.G)) : I → ℂ :=
  fun i => ∑ j, O.D.Δ (O.y i) ((O.source i).point j) * O.P.J ((O.source i).point j) f

def Ordinary.stable (O : Ordinary F I) (g : SchwartzBruhat (Space O.H)) : I → ℂ :=
  fun i => ∑ j, O.Q.J ((O.target i).point j) g

def Pair.first (N : Pair F I) (g : SchwartzBruhat N.A.lie) : I → ℂ :=
  fun i => ∑ j, N.P.J ((N.left i).point j) g

def Pair.second (N : Pair F I) (g : SchwartzBruhat N.B.lie) : I → ℂ :=
  fun i => ∑ j, N.Q.J ((N.right i).point j) g

/-- The central variables of the two tensor decompositions are independent. -/
structure Branch (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) where
  O : Ordinary F I
  N : Pair F I
  Z : Center I
  W : Center I
  split : ∀ g, O.stable g ∈ Submodule.span ℂ
    {r | ∃ b k, r = W.pull b * N.second k}

end

open scoped SimultaneousTransfer.PointInstances
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
  {A : LocalMatching X Y} {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
  (C : Descent.Parameters A S T) (t : T) (U : Set (Descent.Rows A))

/-- Stable lifting on elementary tensors, allowing the neighborhood to shrink. -/
def Lifts (B : Branch F U) : Prop :=
  ∀ a b k, ∃ g : Y.tests.Test, ∀ᶠ i in comap (fun i : U => i.val) (C.near t),
    Y.tests.orbital i.val.val g = B.Z.pull a i * B.W.pull b i * B.N.first k i

/-- The source expansion is a finite sum of ordinary Lie algebra matching
rows times central tests. The finite span includes the empty expansion. -/
def Expands (f : X.tests.Test) : Prop :=
  (fun i : U => A.rows.row i.val f) ∈ Submodule.span ℂ
    {r | ∃ B : Branch F U, Lifts C t U B ∧ ∃ a h, r = B.Z.pull a * B.O.matching h}

end

/-- Composition on the Lie algebra, followed by descent and clopen patching
of ordinary and twisted group orbital integrals. -/
def CentralizerTransferStatement : Prop :=
  MatchingStatement.{0} → LieTrace.OrdinaryImplicationStatement.{0} →
  LieTrace.NonstandardImplicationStatement →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ {I : Type} (B : Branch F I) f, B.O.matching f ∈ Submodule.span ℂ
      {r | ∃ b k, r = B.W.pull b * B.N.first k}) ∧
    ∀ (X : SourceSpace F) (Y : StableSpace F) (A : LocalMatching X Y)
      {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
      (C : Descent.Parameters A S T),
      (∀ t U, U ∈ C.near t → ∀ f, Expands C t U f → ∃ g : Y.tests.Test,
        ∀ᶠ p in C.near t, Y.tests.orbital p.val g = A.rows.row p f) ∧
      (ZeroDimensionalSpace T →
        (∀ t f, ∃ U ∈ C.near t, Expands C t U f) →
        ∀ f : X.tests.Test, ∃ g : Y.tests.Test, Matches A.A f g)

end Langlands.Endoscopy.Transfer.Centralizer
