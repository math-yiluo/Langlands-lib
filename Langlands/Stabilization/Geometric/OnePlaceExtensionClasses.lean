import Langlands.Stabilization.Geometric.LeviExtensionOrbits
import Langlands.Stabilization.Geometric.UnramifiedLeviTransferProof
import Langlands.Stabilization.Geometric.UnipotentColumnTransfers
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Computing the added-place extension classes from the matrix action -/

noncomputable section
open Langlands.Global Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r s

namespace Langlands.Stabilization.Geometric

namespace UnramifiedLeviSystem

variable (U : UnramifiedLeviSystem.{u,v,w})

abbrev StableEntry := Σ p, U.stable p

abbrev Other (p : U.Pair) (h : U.QuasiSplit p) :=
  {e : U.Ext p (U.trivial p h) // e ≠ U.self p h}

def branch (a : U.StableEntry) (h : U.QuasiSplit a.1) (e : U.Other a.1 h) : U.StableEntry :=
  ⟨U.target a.1 _ e.val, U.transport a.1 _ e.val (U.trivialClasses a.1 h a.2)⟩

/-- Matching of the input data in the recursion defining the stable function.
The relation can be confined to the entries reached by the chosen labels. -/
structure Matching where
  rel : U.StableEntry → U.StableEntry → Prop
  active : ∀ a b, rel a b → (U.QuasiSplit a.1 ∧ U.Unramified a.1 ↔
    U.QuasiSplit b.1 ∧ U.Unramified b.1)
  step : ∀ a b, rel a b → ∀ (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1)
    (hb : U.QuasiSplit b.1 ∧ U.Unramified b.1),
    U.transferred a.1 (U.stableIncl a.1 a.2) = U.transferred b.1 (U.stableIncl b.1 b.2) ∧
    ∃ σ : U.Other a.1 ha.1 ≃ U.Other b.1 hb.1, ∀ e,
      U.coeff a.1 _ e.val = U.coeff b.1 _ (σ e).val ∧
      rel (U.branch a ha.1 e) (U.branch b hb.1 (σ e))

namespace Matching

variable {U}

def refl (U : UnramifiedLeviSystem.{u,v,w}) : U.Matching where
  rel := Eq
  active _ _ h := by subst h; rfl
  step _ _ h _ _ := by subst h; exact ⟨rfl,Equiv.refl _,fun _ => ⟨rfl,rfl⟩⟩

theorem stable (P : U.Matching) (a : U.StableEntry) : ∀ b, P.rel a b →
    U.stableFunction a.1 a.2 = U.stableFunction b.1 b.2 := by
  induction a using (measure fun z : U.StableEntry => U.dimension z.1).wf.induction with
  | h a ih =>
    intro b h
    by_cases ha : U.QuasiSplit a.1 ∧ U.Unramified a.1
    · have hb := (P.active a b h).mp ha
      obtain ⟨ht,σ,hσ⟩ := P.step a b h ha hb
      rw [U.stableFunction_eq a.1 ha.1 ha.2, U.stableFunction_eq b.1 hb.1 hb.2, ht]
      congr 1
      apply Fintype.sum_equiv σ
      intro e
      exact congrArg₂ (· * ·) (hσ e).1 (ih (U.branch a ha.1 e)
        (U.dimension_lt a.1 ha.1 e.val e.property) _ (hσ e).2)
    · have hb := mt (P.active a b h).mpr ha
      rw [stableFunction, dite_eq_right ha, stableFunction, dite_eq_right hb]

end Matching
end UnramifiedLeviSystem

open Endoscopy.Generic Coefficient CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace CoefficientCase.IdentityAuxiliaries.SourceGeometry

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    (D : SourceGeometry X L) (q : FinitePlace F) (b : D.E.Class)

/-- Local model and the comparison with ordinary classes at each product
position. The coefficient is specified in the matrix normalization. -/
structure OnePlace where
  U : UnramifiedLeviSystem.{u,u,u}
  pair : U.Pair
  datum : U.Datum pair
  M : U.LocalModel.{u,u,u,u,u,u} pair datum
  place : M.model.Place ↪ FinitePlace F
  v : M.model.Place
  at_q : place v = q
  single : M.places = {v}
  element : D.I b → M.model.endoClasses M.places
  classes : ∀ l : D.I b, ∀ i : D.E.Product b,
    M.model.classes M.places ≃ (R.indexRow (D.product ⟨⟨b,l⟩,i⟩)).classes
  factor : ∀ l i k, M.model.transferFactor M.places (element l) k =
    (R.indexRow (D.product ⟨⟨b,l⟩,i⟩)).factor (classes l i k)
  orbital : ∀ l i k, M.model.weighted M.top M.places k =
    (R.indexRow (D.product ⟨⟨b,l⟩,i⟩)).orbital (classes l i k)
  W : Type s
  [grp : Group W]
  [top : TopologicalSpace W]
  ambient : MatrixLGroup W
  levi : MatrixLGroup W
  B : LeviPlacement ambient levi
  Y : B.Representatives (D.E.pair b)
  indices : Y.Indices
  list : B.ListData (U.Ext pair datum)
  normalization : ∀ e, U.coeff pair datum e = (iLevi (list.datum e) B.datum : ℂ)

namespace OnePlace

attribute [local instance] OnePlace.grp OnePlace.top

variable {D q b} (T : D.OnePlace q b)

abbrev entry (e : T.U.Ext T.pair T.datum) (l : D.I b) : T.U.StableEntry :=
  ⟨T.U.target T.pair T.datum e,T.U.transport T.pair T.datum e (T.M.toDatum (T.element l))⟩

def base (g : D.E.Over b) : T.U.Ext T.pair T.datum :=
  T.Y.identify T.list g (D.E.pair b g).extensions.point

/-- Stable matching at one representative of each orbit, and matching
of the local recursion under the stabilizer of the Levi mark. -/
structure StableRows where
  comparison : T.U.Matching
  transport : ∀ g x l, comparison.rel (T.entry (T.base g) l)
    (T.entry (T.Y.identify T.list g ((T.Y.action g).project x •
      (D.E.pair b g).extensions.point)) l)
  value : ∀ g l i, T.U.stableFunction (T.entry (T.base g) l).1 (T.entry (T.base g) l).2 =
    H.indexStable R K (D.flag ⟨⟨⟨b,l⟩,g⟩,i⟩)

variable {T} (P : T.StableRows)

include P in
theorem StableRows.stable (e : T.U.Ext T.pair T.datum) (l : D.I b)
    (i : D.E.Flag ⟨b,T.Y.classify T.list e⟩) :
    T.U.stableFunction (T.entry e l).1 (T.entry e l).2 =
      H.indexStable R K (D.flag ⟨⟨⟨b,l⟩,T.Y.classify T.list e⟩,i⟩) := by
  let g := T.Y.classify T.list e
  obtain ⟨j,hj⟩ := (T.Y.identify T.list g).surjective e
  have hm := (T.Y.orbit T.list g j).mpr (by rw [hj])
  obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hm
  obtain ⟨x,rfl⟩ := (T.Y.action g).onto a
  have h := P.transport g x l
  rw [hj] at h
  exact (P.comparison.stable _ _ h).symm.trans (P.value g l i)

/-- Construct the full extension family, before any active support is selected. -/
def StableRows.classes : D.ExtensionClasses q b where
  U := T.U
  pair := T.pair
  datum := T.datum
  M := T.M
  place := T.place
  v := T.v
  at_q := T.at_q
  single := T.single
  element := T.element
  classes := T.classes
  factor := T.factor
  orbital := T.orbital
  classify := T.Y.classify T.list
  identify := T.Y.identify T.list
  orbit := T.Y.orbit T.list
  coefficient e := (T.normalization e).trans (T.Y.coefficient T.list T.indices e)
  stable := P.stable

end OnePlace
end CoefficientCase.IdentityAuxiliaries.SourceGeometry

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{u,v,w,r,u}}
    {hf : UnipotentFactorizationStatement.{u,v,w,r,u}}
    {hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{u,v,w,r})

/-- It suffices to supply the one-place data and the spanning tests on
the same cofinite domain for the current case and its direct auxiliaries. -/
theorem classes_of_onePlace
    (hm : ∀ {B a}, X.AtIdentity S B a → B.C.proper.Matches)
    (hu : ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (hc : D.Ready c v)
      (kc : ∀ e, D.Ready (D.down hi c e) v), ∃ G : SourceGeometry X (D.sources hi c v hc kc),
      Submodule.span ℂ (G.tests v) = ⊤ ∧
        ∀ i, ∃ T : G.OnePlace.{u,v,w,r,s} v i, Nonempty T.StableRows) :
    D.HasClasses hi := by
  apply D.classes_of_transfers hi transferRows hm
  intro B a c
  filter_upwards [hu c] with q hq
  intro hc kc
  obtain ⟨G,hg,he⟩ := hq hc kc
  refine ⟨G,hg,fun i => ?_⟩
  obtain ⟨T,⟨V⟩⟩ := he i
  exact ⟨V.classes⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily

end Langlands.Stabilization.Geometric
