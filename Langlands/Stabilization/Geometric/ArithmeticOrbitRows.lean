import Langlands.Stabilization.Geometric.StableExtensionTransport
import Langlands.Stabilization.Geometric.StableFlagTransfer

/-! # Arithmetic rows from representative flags -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe u v w

namespace Langlands.Stabilization.Geometric

open Coefficient CoefficientCase CoefficientCase.IdentityAuxiliaries UnramifiedLeviSystem

theorem UnramifiedLeviSystem.Matching.support {U : UnramifiedLeviSystem.{u,v,w}}
    (T : U.Matching) {a b : U.StableEntry} (h : U.OrdinarySupport a) (k : T.rel a b) :
    U.OrdinarySupport b := by
  induction h generalizing b with
  | here a ha ht =>
    have hb := (T.active _ _ k).mp ha
    exact .here b hb (ne_of_eq_of_ne (T.step _ _ k ha hb).1.symm ht)
  | proper a ha e hc _ ih =>
    have hb := (T.active _ _ k).mp ha
    obtain ⟨_,σ,hσ⟩ := T.step _ _ k ha hb
    exact .proper b hb (σ e) (ne_of_eq_of_ne (hσ e).1.symm hc) (ih (hσ e).2)

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}

namespace CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {O : H.OrbitPositions R K} (W : O.Blocks L X)

/-- Tests of the ordinary integrals at the marked entries and of the
conjugations generating the finite actions. -/
structure ArithmeticOrbit (q : FinitePlace F) (b : O.E.Class) extends W.ProductIntegrals q b where
  list : inclusion.Enumeration (U.Ext pair datum)
  Y : inclusion.Actions (O.E.pair b)
  full : ∀ g, A.C.proper.IdentifiesCentre J.ambientL (Y.base g).val.group
    (groupDatum (O.group ⟨⟨b,g⟩,(O.E.flagBase ⟨b,g⟩).2⟩))
  sub : (R.X.atLevi (O.basePosition b).1).C.proper.IdentifiesCentre
    J.M.L J.D.datum.group (O.basePosition b).2
  normalization : ∀ e, U.coeff pair datum e = (iLevi (list.datum e).datum J.D.datum : ℂ)
  generators : ∀ l, Y.GeneratorTests list (element l)
  tests : ∀ g l i, H.ArithmeticFlag R K q (Matching.largest U)
    (toProductIntegrals.entry (Y.identify list g (O.E.pair b g).extensions.point) l)
    (W.selection.geometry.flag ⟨⟨⟨b,l⟩,g⟩,i⟩)

namespace ArithmeticOrbit

variable {W} {b : O.E.Class} (Z : W.ArithmeticOrbit q b)
    (P : X.RawFamilies) (h : R.Members X) (k : ∀ e, (K e).Members X)
    (hc : ConjugacyMeasureStatement.{0})

def globalRow : W.GlobalRow q b where
  toProductIntegrals := Z.toProductIntegrals
  list := Z.list
  Y := Z.Y
  full := Z.full
  sub := Z.sub
  normalization := Z.normalization
  flags := {
    comparison := Matching.largest Z.U
    transport := fun g x l => Z.Y.match_move Z.list _ (Z.generators l) g x _
    rows := fun g l i => H.flagRow R K q _ _ P h k hc _ (Z.tests g l i) }

abbrev base (g : O.E.Over b) := Z.Y.identify Z.list g (O.E.pair b g).extensions.point

theorem classify_base (g : O.E.Over b) : Z.Y.classify Z.list (Z.base g) = g :=
  (Z.Y.orbit Z.list g _).mp (MulAction.mem_orbit_self _)

variable (V : O.GlobalOrders)

include P h k hc V in
theorem positive (e : Z.U.Ext Z.pair Z.datum) : 0 < (Z.U.coeff Z.pair Z.datum e).re := by
  have hc' := (Z.globalRow P h k hc).coefficient V e
  let Y := O.E.pair b (Z.Y.classify Z.list e)
  change Z.U.coeff Z.pair Z.datum e = (Y.centerR : ℂ) / Y.centerG at hc'
  rw [hc', ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re]
  exact div_pos (Nat.cast_pos.mpr Y.centerR_pos) (Nat.cast_pos.mpr Y.centerG_pos)

variable (l : W.selection.geometry.I b) (g : O.E.Over b)

include P h k hc V in
/-- It suffices to compare the marked entries of classes with ordinary support. -/
theorem matched (hs : ∀ t, Z.U.OrdinarySupport (Z.entry (Z.base t) l) →
    (Matching.largest Z.U).rel (Z.entry (Z.base t) l) (Z.entry (Z.base g) l)) :
    Z.J.MatchedExtensions (Z.element l) (Z.base g) (Matching.largest Z.U) where
  positive e _ := Z.positive P h k hc V e
  match_entry e he := by
    let t := Z.Y.classify Z.list e
    have hm := Z.Y.match_class Z.list _ (Z.generators l) e (Z.base t) (Z.classify_base t).symm
    exact (Matching.equivalence Z.U).trans hm (hs t ((Matching.largest Z.U).support he hm))

include P h k hc V in
theorem vector_ne (i : O.E.Flag ⟨b,g⟩)
    (hs : ∀ t, Z.U.OrdinarySupport (Z.entry (Z.base t) l) →
      (Matching.largest Z.U).rel (Z.entry (Z.base t) l) (Z.entry (Z.base g) l))
    (hn : H.indexStable R K (W.selection.geometry.flag ⟨⟨⟨b,l⟩,g⟩,i⟩) ≠ 0) :
    Z.J.model.Y.transferVector (Z.element l) ≠ 0 :=
  Z.J.vector_ne_of_matched _ _ (Z.matched P h k hc V l g hs)
    ((Z.globalRow P h k hc).flags.rows g l i) hn

end ArithmeticOrbit
end CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks
end Langlands.Stabilization.Geometric
