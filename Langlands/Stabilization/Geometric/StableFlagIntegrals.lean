import Langlands.Stabilization.Geometric.OnePlaceExtensionClasses
import Langlands.Stabilization.Geometric.UnipotentProductTransfer

/-! # Stable integrals at representative flags from the ordinary rows -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r s

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] {U : UnramifiedLeviSystem.{u,u,u}}

namespace UnramifiedLeviSystem

/-- Comparison at the trivial datum, on the support of the transfer factors. -/
structure OrdinaryRow (q : FinitePlace F) (a : U.StableEntry) (h : U.QuasiSplit a.1)
    (R : BoundedRow.{u}) where
  M : U.LocalModel.{u,u,u,u,u,u} a.1 (U.trivial a.1 h)
  place : M.model.Place ↪ FinitePlace F
  v : M.model.Place
  at_q : place v = q
  single : M.places = {v}
  element : M.model.endoClasses M.places
  label : M.toDatum element = U.trivialClasses a.1 h a.2
  support : (M.model.boundedRow M.top M.places element).Reindex R

theorem OrdinaryRow.transferred {q : FinitePlace F} {a : U.StableEntry}
    {h : U.QuasiSplit a.1} {R : BoundedRow.{u}} (D : OrdinaryRow q a h R) :
    U.transferred a.1 (U.stableIncl a.1 a.2) = R.value := by
  rw [← U.image_trivial a.1 h a.2, ← D.label, ← D.M.transferred_eq,
    D.M.model.transferred_eq_value, D.support.value_eq]

/-- The proper terms subtracted from the ordinary row in STF I, §8. -/
def corrected (a : U.StableEntry) (R : BoundedRow.{u}) : ℂ :=
  if h : U.QuasiSplit a.1 ∧ U.Unramified a.1 then
    R.value - ∑ e : U.Other a.1 h.1, U.coeff a.1 _ e.val *
      U.stableFunction (U.branch a h.1 e).1 (U.branch a h.1 e).2
  else 0

theorem stable_eq_corrected (q : FinitePlace F) (a : U.StableEntry) (R : BoundedRow.{u})
    (h : ∀ ha : U.QuasiSplit a.1 ∧ U.Unramified a.1, Nonempty (OrdinaryRow q a ha.1 R)) :
    U.stableFunction a.1 a.2 = corrected a R := by
  by_cases ha : U.QuasiSplit a.1 ∧ U.Unramified a.1
  · obtain ⟨D⟩ := h ha
    rw [corrected, dite_eq_left ha, U.stableFunction_eq a.1 ha.1 ha.2, D.transferred]
    rfl
  · rw [corrected, dite_eq_right ha, stableFunction, dite_eq_right ha]

theorem stable_unweighted {q : FinitePlace F} {a : U.StableEntry} {R : BoundedRow.{u}}
    (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1) (D : OrdinaryRow q a ha.1 R)
    (he : IsEmpty (U.Other a.1 ha.1)) :
    U.stableFunction a.1 a.2 = R.value := by
  rw [stable_eq_corrected q a R (fun _ => ⟨D⟩), corrected, dite_eq_left ha,
    Fintype.sum_empty, sub_zero]

end UnramifiedLeviSystem

open CoefficientCase UnramifiedLeviSystem

variable [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

namespace OrbitalLevis.Level

variable {L : OrbitalLevis A} (Y : L.Level S)

/-- Parameters of the stable weighted integrals for proper Levis.
Labels outside the chosen domain have no parameter. -/
structure StableParameters (U : UnramifiedLeviSystem.{u,u,u}) where
  entry : ∀ i, (Y.sub i).I.Stable → Option U.StableEntry

variable {Y}

def StableParameters.integral (W : Y.StableParameters U) (i : L.Index)
    (l : (Y.sub i).I.Stable) : ℂ :=
  (W.entry i l).elim 0 fun a => corrected a ((Y.sub i).boundedRow (Y.r i) l)

end OrbitalLevis.Level

namespace CoefficientCase.StableLevel

variable (R : StableLevel A p S) (q : FinitePlace F) (P : U.Matching) (a : U.StableEntry)

/-- In the full group the row is unweighted. In a proper Levi it has a
parameter for the recursion defining the stable weighted integral. -/
def RowAt : R.SourceIndex → Prop
  | .inl x => ∃ ha : U.QuasiSplit a.1 ∧ U.Unramified a.1,
      IsEmpty (U.Other a.1 ha.1) ∧ Nonempty (OrdinaryRow q a ha.1 (R.indexRow (.inl x)))
  | .inr ⟨i,x⟩ => ∃ W : R.X.StableParameters U, R.s = W.integral ∧
      ∃ c, W.entry i ((R.X.sub i).indexFactors x).2 = some c ∧ P.rel a c ∧
        ∀ hc : U.QuasiSplit c.1 ∧ U.Unramified c.1,
          Nonempty (OrdinaryRow q c hc.1 (R.indexRow (.inr ⟨i,x⟩)))

theorem stable_at (x : R.ResidualIndex) (h : R.RowAt q P a x.val) :
    U.stableFunction a.1 a.2 = R.indexStableIntegral x := by
  rcases x with ⟨x | ⟨i,x⟩,hx⟩
  · obtain ⟨ha,he,⟨D⟩⟩ := h
    refine (stable_unweighted ha D he).trans ?_
    change (R.X.full.boundedRow _ (R.X.full.indexFactors x).2).value =
      R.X.full.I.stableUnramifiedOrbital _ _
    rw [← R.X.full.transferredIntegral_unit, BoundedRow.value, BoundedRow.entries,
      Multiset.map_map]
    rfl
  · obtain ⟨W,hw,c,he,hac,hc⟩ := h
    refine (P.stable a c hac).trans ((stable_eq_corrected q c _ hc).trans ?_)
    change _ = R.s i ((R.X.sub i).indexFactors x).2
    rw [hw, OrbitalLevis.Level.StableParameters.integral, he]
    rfl

end CoefficientCase.StableLevel

namespace CoefficientCase.IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)
    (q : FinitePlace F) (P : U.Matching) (a : U.StableEntry)

def FlagRow : H.FlagIndex R K → Prop
  | .inl ⟨e,x⟩ => (K e).RowAt q P a x.val
  | .inr x => R.RowAt q P a x.val.val

theorem stable_at_flag (x : H.FlagIndex R K) (h : H.FlagRow R K q P a x) :
    U.stableFunction a.1 a.2 = H.indexStable R K x := by
  rcases x with ⟨e,x⟩ | x
  · exact (K e).stable_at q P a x h
  · exact R.stable_at q P a x.val h

namespace SourceGeometry.OnePlace

attribute [local instance] OnePlace.grp OnePlace.top

variable {H R K q} {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    {L : H.Sources R K} {D : SourceGeometry X L} {b : D.E.Class}
    (T : D.OnePlace.{u,v,w,r,s} q b)

/-- Construct the stable comparison from ordinary transfer at representative
flags and matching of the recursions under the Levi stabilizer. -/
def ofOrdinaryRows (J : T.U.Matching)
    (ht : ∀ g x l, J.rel (T.entry (T.base g) l)
      (T.entry (T.Y.identify T.list g ((T.Y.action g).project x •
        (D.E.pair b g).extensions.point)) l))
    (hr : ∀ g l i, H.FlagRow R K q J (T.entry (T.base g) l) (D.flag ⟨⟨⟨b,l⟩,g⟩,i⟩)) :
    T.StableRows where
  comparison := J
  transport := ht
  value g l i := H.stable_at_flag R K q J _ _ (hr g l i)

end SourceGeometry.OnePlace
end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
