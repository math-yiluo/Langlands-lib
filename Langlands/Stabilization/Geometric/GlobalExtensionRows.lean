import Langlands.Stabilization.Geometric.GlobalExtensionOrbits

/-! # Arithmetic realization of the global extension classes -/

noncomputable section
open Langlands.Global Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Geometric

open Coefficient CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}

namespace CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {O : H.OrbitPositions R K} (W : O.Blocks L X)

/-- The global extension list and comparison data at one Levi position.
Both fixed centres are compared only at representative positions. -/
structure GlobalRow (q : FinitePlace F) (b : O.E.Class) extends W.ProductIntegrals q b where
  list : inclusion.Enumeration (U.Ext pair datum)
  Y : inclusion.Actions (O.E.pair b)
  full : ∀ g, A.C.proper.IdentifiesCentre J.ambientL (Y.base g).val.group
    (groupDatum (O.group ⟨⟨b,g⟩,(O.E.flagBase ⟨b,g⟩).2⟩))
  sub : (R.X.atLevi (O.basePosition b).1).C.proper.IdentifiesCentre
    J.M.L J.D.datum.group (O.basePosition b).2
  normalization : ∀ e, U.coeff pair datum e = (iLevi (list.datum e).datum J.D.datum : ℂ)
  flags : toProductIntegrals.StableFlags (Y.identify list)

namespace GlobalRow

variable {W} {b : O.E.Class} (Z : W.GlobalRow q b) (V : O.GlobalOrders)

include V in
theorem ambient (g : O.E.Over b) :
    ExtensionMark.order Z.J.ambientL (Z.Y.base g).val.group = (O.E.pair b g).centerG :=
  (V.full.order_eq _ (Z.full g)).trans
    (congrArg TransferOrders.center (V.ambient ⟨⟨b,g⟩,(O.E.flagBase ⟨b,g⟩).2⟩))

include V in
theorem levi (g : O.E.Over b) :
    ExtensionMark.order Z.J.M.L Z.J.D.datum.group = (O.E.pair b g).centerR :=
  ((V.sub (O.basePosition b).1).order_eq _ Z.sub).trans
    (congrArg TransferOrders.center (V.descent ⟨b,(O.E.productBase b).2⟩ g))

include V in
theorem coefficient (e : Z.U.Ext Z.pair Z.datum) :
    Z.U.coeff Z.pair Z.datum e =
      ((O.E.pair b (Z.Y.classify Z.list e)).centerR : ℂ) /
        (O.E.pair b (Z.Y.classify Z.list e)).centerG := by
  rw [Z.normalization,Z.Y.coefficient,Z.ambient V,Z.levi V (Z.Y.classify Z.list e)]

theorem stable (e : Z.U.Ext Z.pair Z.datum) (l : W.selection.geometry.I b)
    (i : O.E.Flag ⟨b,Z.Y.classify Z.list e⟩) :
    Z.U.stableFunction (Z.entry e l).1 (Z.entry e l).2 =
      H.indexStable R K
        (W.selection.geometry.flag ⟨⟨⟨b,l⟩,Z.Y.classify Z.list e⟩,i⟩) := by
  let g := Z.Y.classify Z.list e
  obtain ⟨j,hj⟩ := (Z.Y.identify Z.list g).surjective e
  have hm := (Z.Y.orbit Z.list g j).mpr (by rw [hj])
  obtain ⟨x,rfl⟩ := MulAction.mem_orbit_iff.mp hm
  have h := Z.flags.transport g x l
  rw [hj] at h
  exact (Z.flags.comparison.stable _ _ h).symm.trans
    (H.stable_at_flag R K q _ _ _ (Z.flags.rows g l i))

/-- The class comparison uses the actual one-place splitting model and
recovers its factors from the measured transfer comparisons. -/
def classesOfGlobal (P : X.RawFamilies) (ha : A ∈ X.cases)
    (hs : ∀ i, (R.L.levi i).M ∈ X.cases) (hc : ConjugacyMeasureStatement.{0}) :
    W.selection.geometry.ExtensionClasses q b where
  U := Z.U
  pair := Z.pair
  datum := Z.datum
  M := Z.J.model.singletonModel Z.J.outside Z.J.fundamental
  place := Z.J.model.embedding
  v := Z.J.model.point Z.J.outside
  at_q := Z.J.model.at_point Z.J.outside
  single := Z.J.model.singleton Z.J.outside
  element := Z.element
  classes := Z.classes
  factor l i := R.factor_at P ha hs hc (Z.element l) _ (Z.classes l i) (Z.measured l i)
  orbital := Z.orbital
  classify := Z.Y.classify Z.list
  identify := Z.Y.identify Z.list
  orbit := Z.Y.orbit Z.list
  coefficient := Z.coefficient V
  stable := Z.stable

end GlobalRow
end CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})

/-- On the cofinite domain for each case, ask for columns and the
arithmetic comparison at the same positions and with the same blocks. -/
def GlobalRows : Prop :=
  ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v),
    ∃ O : (D.aux hi c).OrbitPositions (D.level hi c v h)
        (fun e => D.level hi (D.down hi c e) v (k e)),
      ∃ W : O.Blocks (D.sources hi c v h k) X, W.selection.geometry.Columns v ∧
        Nonempty O.GlobalOrders ∧ ∀ b, Nonempty (W.GlobalRow v b)

theorem classes_of_globalRows (hc : ConjugacyMeasureStatement.{0}) (h : D.GlobalRows hi) :
    D.HasClasses hi := by
  intro B a c
  filter_upwards [h c] with v hv
  intro r k
  obtain ⟨O,W,hW,⟨V⟩,hZ⟩ := hv r k
  refine ⟨W.selection.geometry,hW,fun b => ?_⟩
  obtain ⟨Z⟩ := hZ b
  exact ⟨Z.classesOfGlobal V P c.member (D.original c).L.member hc⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily
end Langlands.Stabilization.Geometric
