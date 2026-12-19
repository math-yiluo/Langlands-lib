import Langlands.Endoscopy.Weighted.CentralSupport
import Langlands.Endoscopy.Weighted.EquisingularSlices
import Langlands.Endoscopy.Weighted.InducedExtension

/-! # Testwise lifting to auxiliary spaces and the equisingular expansion -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t e l s k
variable {B : Tests.{u,v}} {C Y : Type s} [TopologicalSpace C] [TopologicalSpace Y]

/-- Near the chosen class, the translated lift is represented test by test
on the local dual and nearby regular evaluations. Only the latter have to
be combinations of regular evaluations on the indicated auxiliary fiber. -/
def Auxiliary.LocalLift (D : Auxiliary B) (q : B.Index → C) (V : Set B.Index)
    (c : C) (x : D.C) (p : D.aux.Index → Y) (d : C → Y) : Prop :=
  ContinuousAt d c ∧
  (∀ᶠ j in classFilter q c, j ∈ V →
    D.atCenter x (B.eval j) ∈ regularSpan D.aux (p ⁻¹' {d (q j)})) ∧
  ∀ f : D.aux.Q, ∃ h : B.Q,
    (∀ τ ∈ geometricAt B (classFilter q c), D.atCenter x τ f = τ h) ∧
    ∀ᶠ j in classFilter q c, j ∈ V → D.atCenter x (B.eval j) f = B.eval j h

/-- Transport of support and simultaneous commutation on a neighborhood. -/
def LiftGermTransportStatement : Prop :=
  ∀ (B : Tests.{u,v}) (C Y : Type s) [TopologicalSpace C] [TopologicalSpace Y]
    (D : Auxiliary B) (q : B.Index → C) (V : Set B.Index) (c : C) (x : D.C)
    (p : D.aux.Index → Y) (d : C → Y)
    [FiniteDimensional ℂ (LocalTests D.aux (classFilter p (d c)))],
    Detects B (classFilter q c) V → D.LocalLift q V c x p d →
    (geometricAt B (classFilter q c)).map (D.atCenter x) ≤
      geometricAt D.aux (classFilter p (d c)) ∧
    (∀ U ∈ classFilter p (d c), ∀ᶠ j in classFilter q c, j ∈ V →
      D.atCenter x (B.eval j) ∈ regularSpan D.aux U) ∧
    ∀ g g', IsGerm D.aux (classFilter p (d c)) g → IsGerm B (classFilter q c) g' →
      ∀ᶠ j in classFilter q c, j ∈ V → g (D.atCenter x (B.eval j)) = D.atCenter x (g' (B.eval j))

/-- Each central translate uses an auxiliary class map and the ordinary
quotient integral at its image class. -/
structure AuxiliarySlices (D : Auxiliary B) (q : B.Index → C) (V : Set B.Index) (c : C) where
  height : AuxiliaryHeight D q
  Y : Type s
  [top : TopologicalSpace Y]
  [t2 : T2Space Y]
  [lc : LocallyCompactSpace Y]
  [td : TotallyDisconnectedSpace Y]
  p : D.aux.Index → Y
  O : OrbitalSpace D.aux p
  d : D.C → C → Y
  lift : ∀ x, D.LocalLift q V c x p (d x)
  slices : LeviSlices.{u,v,s,e} D.ordinary O
  regularity : ∀ x, slices.AtClass (d x c)

attribute [instance] AuxiliarySlices.top AuxiliarySlices.t2 AuxiliarySlices.lc AuxiliarySlices.td

/-- The same ordinary germ on the stable tests works for every auxiliary node. -/
def AuxiliaryExpansionStatement : Prop :=
  ∀ (B : Tests.{u,v}) (C : Type s) [TopologicalSpace C] [LocallyCompactSpace C]
    (D : Auxiliary B) (q : B.Index → C) (V : Set B.Index) (c : C),
    Detects B (classFilter q c) V → AuxiliarySlices.{u,v,e,s} D q V c →
    ∀ g', IsGerm B (classFilter q c) g' → ∃ W : LiftGerms D,
      W.Expands (classFilter q c) V g' ∧ ∀ x ∈ W.points, (W.terms x).Vanishes (W.nearClass x)

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : InducedRegular.{u,v,w,t,e,l} F}

/-- Integration and class-lifting hypotheses for equisingular supports. -/
def InducedClasses.Slices (H : InducedClasses.{u,v,w,t,e,l,s,k} P) : Prop :=
  ∀ c, Equisingular H.M (H.y c) →
    (∃ D : LeviSlices.{u,v,s,e} P.R H.ordinary, D.M = P.M ∧ D.AtClass (H.d c)) ∧
    ∀ n, Nonempty (AuxiliarySlices.{u,v,e,s} (P.aux n) H.q P.L.ambient c)

/-- Construct the equisingular comparison used by the induced identity. -/
def ClassGermStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : InducedRegular.{u,v,w,t,e,l} F)
    (H : InducedClasses.{u,v,w,t,e,l,s,k} P), H.Slices → H.Germs

def AuxiliaryGermsStatement : Prop :=
  LiftGermTransportStatement.{u,v,s} ∧ AuxiliaryExpansionStatement.{u,v,e,s} ∧
    ClassGermStatement.{u,v,w,t,e,l,s,k}

end Langlands.Endoscopy.Weighted.Unramified
