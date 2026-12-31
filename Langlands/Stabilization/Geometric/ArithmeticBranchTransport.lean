import Langlands.Stabilization.Geometric.GlobalExtensionElements

/-! # Comparing the ordinary terms and the principal extension lists -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {q : FinitePlace F}
    {U : UnramifiedLeviSystem.{0,0,0}} {a b : U.StableEntry}

namespace UnramifiedLeviSystem

/-- An ordinary contribution in the recursion, with the principal Levi datum
and the actual list of extensions. The self coset contains the identity. -/
structure PrincipalModel (q : FinitePlace F) (a : U.StableEntry) (ha : U.QuasiSplit a.1) where
  A : CoefficientCase.{0,0,0,0} F
  B : CoefficientCase.{0,0,0,0} F
  J : ArithmeticRow A B q U a.1 (U.trivial a.1 ha)
  group : J.D.datum.group = J.M.L.group
  identity : J.D.datum.s = 1
  l : J.model.Y.endoClasses J.places
  label : J.model.toDatum l = U.trivialClasses a.1 ha a.2
  ι : J.Inclusion
  list : ι.Enumeration (U.Ext a.1 (U.trivial a.1 ha))
  self : 1 ∈ (J.ambientMark (list.datum (U.self a.1 ha))).elements
  weight : ∀ i, U.coeff a.1 _ i = (iLevi (list.datum i).datum J.D.datum : ℂ)

namespace PrincipalModel

variable {ha : U.QuasiSplit a.1} {hb : U.QuasiSplit b.1}
    (P : PrincipalModel q a ha) (Q : PrincipalModel q b hb)

abbrev support := (P.J.model.Y.transferVector P.l).support

abbrev factor (k : ↥P.support) := P.J.model.Y.transferFactor P.J.places P.l k.val

abbrev orbital (k : ↥P.support) := P.J.model.Y.weighted P.J.model.top P.J.places k.val

theorem ordinary : U.transferred a.1 (U.stableIncl a.1 a.2) = ∑ k : ↥P.support,
    P.factor k * P.orbital k := by
  have he := P.J.model.transferred P.l
  rw [P.label,U.image_trivial] at he
  rw [← he,UnramifiedLeviSplitting.transferred]
  rw [finsum_eq_sum_of_support_subset (s := P.support) _ ?_,← Finset.sum_attach,
    Finset.attach_eq_univ]
  intro k hk
  apply Finsupp.mem_support_iff.mpr
  exact left_ne_zero_of_mul hk

abbrev coset (i : U.Ext a.1 (U.trivial a.1 ha)) := (P.J.ambientMark (P.list.datum i)).elements

def cosets : U.Ext a.1 (U.trivial a.1 ha) ≃ ↥(Set.range P.coset) :=
  Equiv.ofInjective P.coset fun _ _ h => P.list.lookup.injective (P.ι.elements_injective h)

theorem one_iff (i : U.Ext a.1 (U.trivial a.1 ha)) : 1 ∈ (P.cosets i).val ↔ i = U.self a.1 ha := by
  refine ⟨fun h => P.list.unique (P.ι.eq_of_mem (P.list.incidence i)
    (P.list.incidence _) h P.self),?_⟩
  rintro rfl
  exact P.self

theorem levi_order : barredCentreOrder P.J.D.datum = 1 := by
  have h : fixedH P.J.D.datum = fixedG P.J.M.L.untwisted := by
    unfold fixedH EndoscopicDatum.dual
    rw [P.group]
    rfl
  rw [barredCentreOrder,h,Subgroup.relIndex_self]

/-- The finite supports may use different normalizations. Transfer factors
and orbital integrals have reciprocal changes. Compare centres only for
corresponding semisimple cosets. -/
structure Change where
  classes : ↥P.support ≃ ↥Q.support
  scale : ↥P.support → ℂ
  transfer : ∀ k, P.factor k = scale k * Q.factor (classes k)
  weighted : ∀ k, Q.orbital (classes k) = scale k * P.orbital k
  move : ↥(Set.range P.coset) ≃ ↥(Set.range Q.coset)
  principal : 1 ∈ (move (P.cosets (U.self a.1 ha))).val
  orders : ∀ i j, move (P.cosets i) = Q.cosets j →
    barredCentreOrder (P.list.datum i).datum = barredCentreOrder (Q.list.datum j).datum

namespace Change

variable {P Q} (D : P.Change Q)

include D in
theorem transferred : U.transferred a.1 (U.stableIncl a.1 a.2) =
    U.transferred b.1 (U.stableIncl b.1 b.2) := by
  rw [P.ordinary,Q.ordinary]
  apply Fintype.sum_equiv D.classes
  intro k
  rw [D.transfer,D.weighted]
  ring

def index : U.Ext a.1 (U.trivial a.1 ha) ≃ U.Ext b.1 (U.trivial b.1 hb) :=
  P.cosets.trans (D.move.trans Q.cosets.symm)

theorem move_index (i) : D.move (P.cosets i) = Q.cosets (D.index i) :=
  (Q.cosets.apply_symm_apply _).symm

theorem self : D.index (U.self a.1 ha) = U.self b.1 hb := by
  rw [← Q.one_iff,← D.move_index]
  exact D.principal

def other : U.Other a.1 ha ≃ U.Other b.1 hb :=
  D.index.subtypeEquiv fun i => by
    rw [← D.self,D.index.injective.ne_iff]

theorem coeff (e : U.Other a.1 ha) : U.coeff a.1 _ e.val = U.coeff b.1 _ (D.other e).val := by
  change U.coeff a.1 _ e.val = U.coeff b.1 _ (D.index e.val)
  rw [P.weight,Q.weight]
  simp only [iLevi, (P.list.incidence e.val).1,(Q.list.incidence (D.index e.val)).1,
    ite_true,P.levi_order,Q.levi_order,D.orders _ _ (D.move_index e.val)]

end Change
end PrincipalModel

/-- A relation closed under transport of the ordinary arithmetic data
at active entries and the corresponding nonprincipal branches. -/
structure ArithmeticMatching (q : FinitePlace F) (U : UnramifiedLeviSystem.{0,0,0}) where
  rel : U.StableEntry → U.StableEntry → Prop
  active : ∀ a b, rel a b → (U.QuasiSplit a.1 ∧ U.Unramified a.1 ↔
    U.QuasiSplit b.1 ∧ U.Unramified b.1)
  models : ∀ a b, rel a b → ∀ (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1)
    (hb : U.QuasiSplit b.1 ∧ U.Unramified b.1),
    ∃ (P : PrincipalModel q a ha.1) (Q : PrincipalModel q b hb.1) (D : P.Change Q),
      ∀ e, rel (U.branch a ha.1 e) (U.branch b hb.1 (D.other e))

namespace ArithmeticMatching

variable (T : ArithmeticMatching q U)

def matching : U.Matching where
  rel := T.rel
  active := T.active
  step a b h ha hb := by
    obtain ⟨P,Q,D,hd⟩ := T.models a b h ha hb
    exact ⟨D.transferred,D.other,fun e => ⟨D.coeff e,hd e⟩⟩

theorem profile (h : T.rel a b) (n : ℕ) : U.profile n a = U.profile n b :=
  T.matching.profile_eq n a b h

end ArithmeticMatching
end UnramifiedLeviSystem

namespace ArithmeticRow.Inclusion

variable {p : U.Pair} {m : U.Datum p} {J : ArithmeticRow A B q U p m}
    {ι : J.Inclusion} (L : ι.Enumeration (U.Ext p m))
    [Finite ι.Outer] [∀ g : ι.Classes, Finite (ι.datum g).datum.Out]
    {ambient : LeviWeylAction.{0}} (W : ι.WeylData ambient)

/-- It suffices to transport the ordinary data for the chosen generators
of the finite extension actions. -/
theorem Enumeration.profiles_of_arithmetic (l : J.model.Y.endoClasses J.places)
    (s : Set ι.stabilizer) (hs : ∀ g, Subgroup.closure (W.actions.project g '' s) = ⊤)
    (h : ∀ x ∈ s, ∀ e e', (L.lookup e).val.move x.val = (L.lookup e').val →
      ∃ T : ArithmeticMatching q U, T.rel (J.targetEntry e l) (J.targetEntry e' l)) :
    L.Profiles l := by
  apply (W.generators_iff L l).mp
  refine ⟨s,hs,?_⟩
  intro x hx e e' he
  obtain ⟨T,ht⟩ := h x hx e e' he
  exact ⟨T.matching,ht⟩

end ArithmeticRow.Inclusion

namespace CoefficientCase.StableLevel

variable {p : A.ζ.Part A.V} {S : Finset (Place F)} {R : StableLevel A p S}

theorem atAdded_of_arithmetic (i : R.L.Index) (k : (R.X.sub i).I.Stable)
    (W : R.X.StableParameters U) (hw : R.s = W.integral) (he : W.entry i k = some b)
    (T : ArithmeticMatching q U) (h : T.rel a b)
    (ht : ∀ hb : U.QuasiSplit b.1 ∧ U.Unramified b.1, Nonempty (R.PrincipalTest q b hb.1 i k)) :
    R.AtAdded q a i k :=
  ⟨W,hw,b,he,T.profile h _,ht⟩

end CoefficientCase.StableLevel

end Langlands.Stabilization.Geometric
