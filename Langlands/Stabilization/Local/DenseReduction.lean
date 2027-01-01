import Langlands.Stabilization.Local.SplitReduction

/-! # Density and the vanishing reduction of MW X.3.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Topology

namespace Langlands.Stabilization.Local.DenseReduction

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted FiniteEpsilon FiniteEpsilon.Family PadicKey
open scoped Endoscopy.SimultaneousTransfer.PointInstances Endoscopy.GeometricTransfer.RealStable
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe v w v' w' u

structure Inputs : Prop where
  uniform : UniformExtensionStatement.{0,0,0}
  tested : TestedPlaces.Statement.{v,w,v',w',u}
  data : TestedPlaces.Inputs.{v,w,v',w',u}
  split : SplitReduction.Statement.{v,w,v',w',u}
  reduction : PadicKey.Reduction.{0,0}

def Available {F : Type} [Field F] [NumberField F]
    (A : TestedPlaces.Data.{v,w,v',w',u} F) (i : A.Index) : Prop :=
  ∃ P : SplitReduction.Prescription A i,
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [IsGalois F K],
      SplitReduction.Realized P K →
        ∃ B : TestedPlaces.Data.{v,w,v',w',u} K, Nonempty (SplitReduction.Comparison A i B)

section
variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V)

/-- Hold the finite family fixed while varying the rational class,
the detecting tests, and the infinite charts. -/
structure Choice where
  realized : FiniteDescent.Realized S
  coverage : GlobalKeys.Coverage.{v,w,v',w',u} S
  a : InfiniteKeys.Sample.{v,w,v',w',u} S
  f : S.Test
  detects : ∀ i, c a.row i (f i) ≠ 0
  regular : ∀ i, let Y := (S.C i).E.levi (a.row.e i)
    ∀ q ∈ (NormData.consistent (Y.pair.reps (a.row.p i))).reps, q ∈ (S.A i).L.L.regular
  X : InfinitePlace F → RealKey.Data
  p : ∀ z, (X z).Row
  g : ∀ z, (X z).Test
  reads : ∀ z, Nonempty (a.Reads z (X z) (p z) (g z))
  smooth : ∀ z, (X z).Regularity ∧ Dense (InfiniteKeys.rows.{v,w,v',w',u} (X z))

def Choice.data {S : Family R V} (C : Choice.{v,w,v',w',u} S) : TestedPlaces.Data.{v,w,v',w',u} F where
  G := G
  M := M
  D := D
  E := E
  R := R
  V := V
  S := S
  realized := C.realized
  coverage := C.coverage
  a := C.a
  f := C.f
  detects := C.detects
  regular := C.regular
  X := C.X
  p := C.p
  g := C.g
  reads := C.reads
  smooth := C.smooth

/-- Points downstairs where normalization applies, or one of the
detected rational classes to which the extension argument applies. -/
def finiteRows (i : ↥V) (e : (S.C i).E.Idx) :
    Set (baseRows ((S.C i).E.levi e).pair) :=
  {d | (∃ p, downstairs ((S.C i).E.levi e).pair p = d ∧
      constantRow (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value) S.laws
        (S.A i).L ((S.C i).E.levi e).pair p = 0) ∨
    ∃ C : Choice.{v,w,v',w',u} S, Available C.data (.inr i) ∧
      ∃ h : C.a.row.e i = e,
        downstairs ((S.C i).E.levi e).pair (h ▸ C.a.row.p i) = d}

end

def realRows (X : RealKey.Data) : Set X.base :=
  {d | (∃ p, X.down p = d ∧ ∀ f, X.ordinary p f = 0) ∨
    ∃ (F : Type) (_ : Field F) (_ : NumberField F)
      (A : TestedPlaces.Data.{v,w,v',w',u} F) (z : InfinitePlace F),
      Available A (.inl z) ∧ ∃ h : A.X z = X, X.down (h ▸ A.p z) = d}

def Statement : Prop :=
  Inputs.{v,w,v',w',u} →
  (∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V),
    FiniteDescent.Realized S → GlobalKeys.Coverage.{v,w,v',w',u} S →
    ∀ i, (∀ e, Dense (finiteRows.{v,w,v',w',u} S i e)) →
      (∀ s, FiniteKeys.Canonical (S := S) s → ∀ e d, s i e d = 0) ∧
      (∀ f : S.allowed i, Agrees (S.C i) f.val) ∧
      (Twisted.exceptional (S.A i).t (S.B i).P.value = ∅ →
        ∀ f, Agrees (S.C i) f)) ∧
  ∀ X : RealKey.Data, X.Regularity → Dense (InfiniteKeys.rows.{v,w,v',w',u} X) →
    Dense (realRows.{v,w,v',w',u} X) →
    (∀ s, X.Canonical s → ∀ d, s d = 0) ∧ ∀ p f, X.changed p f = 0

#check Choice.data
#check finiteRows
#check realRows
#check Statement

end Langlands.Stabilization.Local.DenseReduction
