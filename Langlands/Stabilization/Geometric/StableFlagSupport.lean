import Langlands.Stabilization.Geometric.ArithmeticFlagRows

/-! # Support of the ordinary terms of a stable flag integral -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Stabilization.Geometric

namespace BoundedRow

variable (R : BoundedRow.{u})

/-- An individual nonzero product in the ordinary weighted sum. -/
def HasTerm : Prop := ∃ k ∈ R.support, R.factor k ≠ 0 ∧ R.orbital k ≠ 0

theorem hasTerm_of_ne (h : R.value ≠ 0) : R.HasTerm := by
  by_contra he
  apply h
  rw [value, entries, Multiset.map_map]
  change ∑ k ∈ R.support, R.factor k * R.orbital k = 0
  apply Finset.sum_eq_zero
  intro k hk
  by_contra hn
  exact he ⟨k,hk,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

end BoundedRow

namespace UnramifiedLeviSystem

variable {U : UnramifiedLeviSystem.{u,v,w}}

/-- A possibly contributing ordinary term in the recursion of STF I, §8.
Only proper branches with nonzero coefficient have to be followed. -/
inductive OrdinarySupport (U : UnramifiedLeviSystem.{u,v,w}) : U.StableEntry → Prop
  | here (a : U.StableEntry) (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1)
      (ht : U.transferred a.1 (U.stableIncl a.1 a.2) ≠ 0) : OrdinarySupport U a
  | proper (a : U.StableEntry) (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1)
      (e : U.Other a.1 ha.1) (hc : U.coeff a.1 _ e.val ≠ 0)
      (hb : OrdinarySupport U (U.branch a ha.1 e)) : OrdinarySupport U a

theorem OrdinarySupport.active {a : U.StableEntry} (h : U.OrdinarySupport a) :
    U.QuasiSplit a.1 ∧ U.Unramified a.1 := by
  cases h <;> assumption

theorem ordinarySupport_of_ne (a : U.StableEntry) :
    U.stableFunction a.1 a.2 ≠ 0 → U.OrdinarySupport a := by
  induction a using (measure fun x : U.StableEntry => U.dimension x.1).wf.induction with
  | h a ih =>
    intro hn
    by_cases ha : U.QuasiSplit a.1 ∧ U.Unramified a.1
    · by_cases ht : U.transferred a.1 (U.stableIncl a.1 a.2) = 0
      · rw [U.stableFunction_eq a.1 ha.1 ha.2, ht, zero_sub, neg_ne_zero] at hn
        obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        exact .proper a ha e (left_ne_zero_of_mul he) (ih (U.branch a ha.1 e)
          (U.dimension_lt a.1 ha.1 e.val e.property) (right_ne_zero_of_mul he))
      · exact .here a ha ht
    · exact (hn (by rw [stableFunction,dite_eq_right ha])).elim

/-- At the initial pair one can inspect individual bounded classes. -/
def ParameterSupport (a : U.StableEntry) (R : BoundedRow.{u}) : Prop :=
  ∃ ha : U.QuasiSplit a.1 ∧ U.Unramified a.1, R.HasTerm ∨
    ∃ e : U.Other a.1 ha.1, U.coeff a.1 _ e.val ≠ 0 ∧ U.OrdinarySupport (U.branch a ha.1 e)

theorem parameterSupport_of_ne {U : UnramifiedLeviSystem.{u,u,u}}
    (a : U.StableEntry) (R : BoundedRow.{u})
    (hn : corrected a R ≠ 0) : ParameterSupport a R := by
  by_cases ha : U.QuasiSplit a.1 ∧ U.Unramified a.1
  · refine ⟨ha, or_iff_not_imp_left.mpr fun ht => ?_⟩
    have hz := not_ne_iff.mp (mt (R.hasTerm_of_ne) ht)
    rw [corrected, dite_eq_left ha, hz, zero_sub, neg_ne_zero] at hn
    obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨e,left_ne_zero_of_mul he,ordinarySupport_of_ne _ (right_ne_zero_of_mul he)⟩
  · exact (hn (by rw [corrected,dite_eq_right ha])).elim

end UnramifiedLeviSystem

open CoefficientCase UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {U : UnramifiedLeviSystem.{0,0,0}}

namespace CoefficientCase.StableLevel

variable (R : StableLevel A p S)

/-- The full row has no contributing class, or the proper Levi has no
parameter with a contributing ordinary term at any depth. -/
def NoSupport : R.SourceIndex → Prop
  | .inl x => ¬ (R.indexRow (.inl x)).HasTerm
  | .inr ⟨i,x⟩ => ∃ (U : UnramifiedLeviSystem.{0,0,0}) (W : R.X.StableParameters U),
      R.s = W.integral ∧ ∀ a, W.entry i ((R.X.sub i).indexFactors x).2 = some a →
        ¬ ParameterSupport a (R.indexRow (.inr ⟨i,x⟩))

theorem zero_of_noSupport (x : R.ResidualIndex) (h : R.NoSupport x.val) :
    R.indexStableIntegral x = 0 := by
  rcases x with ⟨x | ⟨i,x⟩,hx⟩
  · have hz := not_ne_iff.mp (mt ((R.indexRow (.inl x)).hasTerm_of_ne) h)
    change R.X.full.I.stableUnramifiedOrbital _ _ = 0
    rw [← R.X.full.transferredIntegral_unit]
    rw [BoundedRow.value, BoundedRow.entries, Multiset.map_map] at hz
    exact hz
  · obtain ⟨U,W,hw,hs⟩ := h
    change R.s i ((R.X.sub i).indexFactors x).2 = 0
    rw [hw, OrbitalLevis.Level.StableParameters.integral]
    cases he : W.entry i ((R.X.sub i).indexFactors x).2 with
    | none => rfl
    | some a => exact not_ne_iff.mp (mt (parameterSupport_of_ne _ _) (hs a he))

end CoefficientCase.StableLevel

namespace ArithmeticRow

variable {a : U.Pair} {m : U.Datum a} (J : ArithmeticRow A B q U a m)

abbrev targetEntry (e : U.Ext a m) (l : J.model.Y.endoClasses J.places) : U.StableEntry :=
  ⟨U.target a m e, U.transport a m e (J.model.toDatum l)⟩

theorem unramified_of_support {e : U.Ext a m} {l : J.model.Y.endoClasses J.places}
    (h : U.OrdinarySupport (J.targetEntry e l)) : J.M.IsUnramifiedAt J.D q := by
  by_contra hr
  apply U.target_ramified a m e _ h.active.2
  apply J.model.ramified.mpr
  refine ⟨J.model.point J.outside,?_⟩
  change ¬ J.M.IsUnramifiedAt J.D (J.model.embedding (J.model.point J.outside))
  rwa [J.model.at_point J.outside]

end ArithmeticRow

namespace CoefficientCase.IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

def NoFlagSupport : H.FlagIndex R K → Prop
  | .inl ⟨e,x⟩ => (K e).NoSupport x.val
  | .inr x => R.NoSupport x.val.val

theorem zero_of_noFlagSupport (x : H.FlagIndex R K) (h : H.NoFlagSupport R K x) :
    H.indexStable R K x = 0 := by
  rcases x with ⟨e,x⟩ | x
  · exact (K e).zero_of_noSupport x h
  · exact R.zero_of_noSupport x.val h

variable {a : U.Pair} {m : U.Datum a} (J : ArithmeticRow A B q U a m)
    (P : U.Matching) (e : U.Ext a m) (l : J.model.Y.endoClasses J.places)
    (x : H.FlagIndex R K)

theorem support_of_flag (h : H.FlagRow R K q P (J.targetEntry e l) x)
    (hn : H.indexStable R K x ≠ 0) : U.OrdinarySupport (J.targetEntry e l) :=
  ordinarySupport_of_ne _ (by rwa [H.stable_at_flag R K q P _ x h])

theorem unramified_of_flag (h : H.FlagRow R K q P (J.targetEntry e l) x)
    (hn : H.indexStable R K x ≠ 0) : J.M.IsUnramifiedAt J.D q :=
  J.unramified_of_support (H.support_of_flag R K J P e l x h hn)

theorem zero_of_ramified_flag (h : H.FlagRow R K q P (J.targetEntry e l) x)
    (hr : ¬ J.M.IsUnramifiedAt J.D q) : H.indexStable R K x = 0 :=
  not_ne_iff.mp (mt (H.unramified_of_flag R K J P e l x h) hr)

variable {H R K}

/-- Outside the classified group positions one can check the parameters
directly or compare with an extension of a ramified Levi datum. -/
theorem OrbitPositions.offFlag (O : H.OrbitPositions R K) (L : H.Sources R K)
    (q : FinitePlace F)
    (hs : ∀ y, L.position (L.flagParameters y) ∉ Set.range O.group →
      H.NoFlagSupport R K y ∨
      ∃ (B : CoefficientCase.{0,0,0,0} F) (U : UnramifiedLeviSystem.{0,0,0})
        (a : U.Pair) (m : U.Datum a) (J : ArithmeticRow A B q U a m)
        (P : U.Matching) (e : U.Ext a m) (l : J.model.Y.endoClasses J.places),
        H.FlagRow R K q P (J.targetEntry e l) y ∧ ¬ J.M.IsUnramifiedAt J.D q)
    (y : H.FlagIndex R K) (hy : L.position (L.flagParameters y) ∉ Set.range O.group) :
    H.indexStable R K y = 0 := by
  rcases hs y hy with h | ⟨B,U,a,m,J,P,e,l,h,hr⟩
  · exact H.zero_of_noFlagSupport R K y h
  · exact H.zero_of_ramified_flag R K J P e l y h hr

end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
