import Langlands.Stabilization.Local.InfiniteKeys

/-! # The tested local terms in the extension argument of MW X.3.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.TestedPlaces

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted FiniteEpsilon FiniteEpsilon.Family SeparatingTests
open scoped Endoscopy.SimultaneousTransfer.PointInstances Endoscopy.GeometricTransfer.RealStable
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe v w v' w' u

structure Inputs : Prop where
  globalKeys : GlobalKeys.Statement.{v,w,v',w',u}
  finite : GlobalKeys.Inputs.{v,w,v',w',u}
  realKey : RealKey.Statement
  realData : RealKey.Inputs
  infiniteKeys : InfiniteKeys.Statement.{v,w,v',w',u}

/-- Test coordinates for one global class, with detection at every place
of the level and realization of the finite epsilon maps. -/
structure Data (F : Type) [Field F] [NumberField F] where
  G : GroupScheme (Spec (CommRingCat.of F))
  M : GroupScheme (Spec (CommRingCat.of F))
  [ag : IsAffine G.X.left]
  [am : IsAffine M.X.left]
  [fg : LocallyOfFiniteType G.X.hom]
  [fm : LocallyOfFiniteType M.X.hom]
  [hg : IsAffineHom G.X.hom]
  [hm : IsAffineHom M.X.hom]
  D : AdelicTwist F G
  E : AdelicTwist F M
  R : ProperLeviMap D E
  V : Finset (FinitePlace F)
  S : Family R V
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

attribute [instance] Data.ag Data.am Data.fg Data.fm Data.hg Data.hm

namespace Data
variable {F : Type} [Field F] [NumberField F] (A : Data.{v,w,v',w',u} F)

abbrev Index := InfinitePlace F ⊕ ↥A.V

def ordinary : A.Index → ℂ
  | .inl z => (A.X z).ordinary (A.p z) (A.g z)
  | .inr i => c A.a.row i (A.f i)

def changed : A.Index → ℂ
  | .inl z => (A.X z).changed (A.p z) (A.g z)
  | .inr i => defect A.a.row i (A.f i)

def ratio (i : A.Index) : ℂ := A.changed i / A.ordinary i

/-- The descent input at one place for the single detecting test, on
the rational classes contributing to the transfer sum. -/
def Agrees : A.Index → Prop
  | .inl z =>
    let X := A.X z
    ∀ a ∈ (X.R (A.p z)).reps, ∀ d, X.B.T d = X.L.point a →
      X.B.endoscopic d (A.g z) = X.B.S.ordinary (X.L.point a) (A.g z)
  | .inr i =>
    let Y := (A.S.C i).E.levi (A.a.row.e i)
    ∀ q ∈ (NormData.consistent (Y.pair.reps (A.a.row.p i))).reps,
      let δ := (A.S.A i).levi.X.tests.eval q
      (A.S.C i).E.integral (A.S.C i).stable δ (A.f i).val =
        (A.S.C i).invariant.integral δ (A.f i).val

end Data

def Statement : Prop :=
  Inputs.{v,w,v',w',u} → ∀ {F : Type} [Field F] [NumberField F] (A : Data.{v,w,v',w',u} F),
    (∀ i, A.ordinary i ≠ 0) ∧
    (∀ i, A.Agrees i → A.changed i = 0 ∧ A.ratio i = 0) ∧
    (∀ (s : A.S.Multipliers) (t : ∀ z, (A.X z).base → ℂ),
      Key s → (∀ z, (A.X z).Canonical (t z)) →
      (∀ i, A.ratio (.inr i) = value A.a.row s i) ∧
      ∀ z, A.ratio (.inl z) = t z ((A.X z).down (A.p z))) ∧
    (∑ i, A.ratio i) = 0

#check Data
#check Data.Agrees
#check Statement

end Langlands.Stabilization.Local.TestedPlaces
