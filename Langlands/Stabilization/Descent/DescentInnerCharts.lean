import Langlands.Stabilization.Descent.DescentEndpointIdentity
import Langlands.Stabilization.Descent.DescentRowAssembly

/-! # Common measured charts on the image of the inner diagrams -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.Descent

open Global GroupScheme StableParameters DescentRefinement DescentGeometry DescentEndpoint
open Endoscopy.Weighted Endoscopy.Nonstandard Nonstandard Nonstandard.Local
open scoped Nonstandard.Local Endoscopy.Weighted.RationalLie GroupScheme.Lie.FieldLie

universe u

namespace DescentInner

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {G B : Pinned F}

/-- The actual occurrences that supply diagrams. The triple here can
already be on the common pin. -/
def OnImage (T : Triple G B) (V : Finset (Place F)) : Prop :=
  ∃ (E : Expansion.{u} F V) (K : E.Torus) (p : Pair E.C) (y : K.Triple p)
    (D : Site K p y) (H J : Pinned F) (C : Fold.Diagram D.S H J)
    (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B J),
    (E.S.input E.i).X.QuasiSplitInner ∧ D.Reads C ∧ CoverIsogeny.Based X ∧
      CoverIsogeny.Based Y ∧ C.Square X Y T

/-- Localize just the first torus with its coroots and the chosen chart. -/
def ExtendsPin {v : Place F} {P : LocalPin v}
    (e : P.group ≅ (GroupScheme.baseChange (Spec.algebraMap F (Geometric.AtPlace F v))).obj G.group) : Prop :=
  ∃ (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure (Geometric.AtPlace F v))
    (a : TorusExtension G P), a.group = e ∧
    letI : Algebra (AlgebraicClosure F) (AlgebraicClosure (Geometric.AtPlace F v)) :=
      emb.toRingHom.toAlgebra
    letI : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure (Geometric.AtPlace F v)) :=
      IsScalarTower.of_algebraMap_eq' emb.comp_algebraMap.symm
    a.Coroots

/-- Ordinary analytic data on one pin. The orbit law concerns individual
rational conjugates with compatible centralizer measures. The expansion
uses linear forms on the first local stable quotients only. -/
structure Measured (G : Pinned F) (V : Finset (Place F)) where
  U : Ordinary.{u} G V
  P : Pins V
  C : Chart U P
  dg : Measures P
  localize : ∀ v, ExtendsPin (G := G) (P := P v) (C.identify v)
  germ : C.GermConditions
  L : ∀ v, Triple (P v) (P v)
  fixed : ∀ v y, (L v).j.push y = y
  orbits : ∀ v, Local.Data (L v) (dg v) (dg v)
  invariant : ∀ v (r : Local.Row (L v) (dg v) (dg v)) i j (g : rationalPoints (P v).group),
    g • r.left.point i = r.right.point j → ∀ f,
      (r.left.orbit i).value f = (r.right.orbit j).value f
  parameter : ∀ v, NilParameter (P v)
  stable : ∀ v X, ToralRegular X → ∃ c : ℝ, ∀ Y ∈ stableToralClass (P v).pin X,
    ∀ g : rationalPoints (P v).group, (parameter v).val (g • Y) = c
  expansion : ∃ (n : ℕ) (w : Fin n → ℂ) (d : Fin n → ∀ v, Module.Dual ℂ (orbits v).left.Q),
    ∀ f φ, C.Extends f φ → C.value dg φ = ∑ i, w i * ∏ v, d i v ((orbits v).left.classOf (f v))

namespace Measured

variable (M : Measured.{u} G V)

def comparison : Comparison M.P M.P := ⟨M.L, M.dg, M.dg, M.orbits⟩

/-- The properties needed for the diagonal presentation. -/
structure Ready (T : Triple G G) : Prop where
  specialize : ∀ v, ∃ s : Specialization T (M.L v),
    s.first.group = M.C.identify v ∧ s.second = s.first
  matching : ∀ v f, Matches (M.L v) (M.dg v) (M.dg v) f f
  common : ∀ v, CommonParameter (M.L v) (M.dg v) (M.dg v) (M.parameter v) (M.parameter v)
  finite : ∀ H, M.C.Represents M.dg H → FiniteSlices M.comparison.first H

/-- Assemble the fields without any selection depending on a test. -/
def self {T : Triple G G} (h : M.Ready T) : SelfComparison.{u} T V where
  U := M.U
  P := M.P
  C := M.C
  D := M.comparison
  specialize v := by
    obtain ⟨s, he, hs⟩ := h.specialize v
    exact ⟨s, he, (congrArg TorusExtension.group hs).trans he⟩
  haar := rfl
  localData := ⟨fun v => ⟨fun f => ⟨f, h.matching v f⟩, fun f => ⟨f, h.matching v f⟩⟩,
    fun v => ⟨_, _, h.common v⟩⟩
  germ := M.germ
  finite := h.finite

end Measured

/-- Choose the ordinary data once per first pin and set of places on the
image, independently of any witnesses for the occurrence. -/
def Measurements :=
  ∀ {F : Type} [Field F] [NumberField F] (G : Pinned F) (V : Finset (Place F)),
    (∃ T : Triple G G, OnImage.{u} T V ∧ GoodPlaces T V ∧ (∀ y, T.j.push y = y)) →
    Measured.{u} G V

end DescentInner

open DescentInner

/-- Ordinary orbital and finite expansion laws give the measured
identity comparison on every identity triple on the given pin. -/
def DescentInnerChartsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {G : Pinned F}
    (M : Measured.{u} G V) (T : Triple G G), (∀ y, T.j.push y = y) → M.Ready T

/-- The common charts on precisely the designated inner identity diagrams. -/
def DescentInner.charts (h : DescentInnerChartsStatement.{u})
    (M : Measurements.{u}) : CommonCharts.{u} where
  uses T V := OnImage.{u} T V ∧ Identity T
  common {_K} _ _ {G} T V good d fixed :=
    let A := M G V ⟨T, d.1, good, fixed⟩
    A.self (h A T fixed)

end Langlands.Stabilization.Descent
