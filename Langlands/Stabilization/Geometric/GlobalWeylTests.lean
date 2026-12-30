import Langlands.Stabilization.Geometric.GlobalWeylOrders
import Langlands.Stabilization.Geometric.StableBranchProfiles
import Langlands.Stabilization.Geometric.ArithmeticFamilyRows

/-! # Measured tests on global Weyl classes -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

universe s z

namespace Langlands.Stabilization.Geometric

open Coefficient CoefficientCase CoefficientCase.IdentityAuxiliaries UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {U : UnramifiedLeviSystem.{0,0,0}}

namespace ArithmeticRow.Inclusion

variable {a : U.Pair} {m : U.Datum a} {J : ArithmeticRow A B q U a m}
    {ι : J.Inclusion} (L : ι.Enumeration (U.Ext a m)) (l : J.model.Y.endoClasses J.places)

/-- One comparison per extension, using the mark selected by the orbit quotient. -/
def Enumeration.Profiles : Prop :=
  ∀ e, let t := J.targetEntry e l
       let i := ι.classify (L.lookup e)
       U.profile (U.dimension t.1 + 1) t =
         U.profile (U.dimension t.1 + 1) (J.targetEntry (L.lookup.symm (ι.selected i)) l)

attribute [local instance] outerAction

variable [Finite ι.Outer] [∀ g : ι.Classes, Finite (ι.datum g).datum.Out]
    {ambient : LeviWeylAction.{0}} (T : ι.WeylData ambient)

theorem WeylData.generators_iff : T.actions.GeneratorTests L l ↔ L.Profiles l := by
  constructor
  · intro h e
    apply (matches_iff_profile _ _).mp
    apply T.actions.match_class L l h
    rw [T.classify_eq_lookup,T.classify_eq_lookup,Equiv.apply_symm_apply,ι.classify_selected]
  · intro h
    have he (e : U.Ext a m) : (Matching.largest U).rel (J.targetEntry e l)
        (J.targetEntry (L.lookup.symm (ι.selected (ι.classify (L.lookup e)))) l) :=
      (matches_iff_profile _ _).mpr (h e)
    refine ⟨Set.univ,fun g => ?_,fun x _ e e' hx => ?_⟩
    · rw [Set.image_univ,Set.range_eq_univ.mpr (T.actions.onto g),Subgroup.closure_univ]
    · have hc : ι.classify (L.lookup e') = ι.classify (L.lookup e) :=
        Quotient.sound (show L.lookup e' ∈ MulAction.orbit ι.Outer (L.lookup e) from
          ⟨QuotientGroup.mk' ι.inner x,Subtype.ext hx⟩)
      have ht := he e'
      rw [hc] at ht
      exact (Matching.equivalence U).trans (he e) ((Matching.equivalence U).symm ht)

end ArithmeticRow.Inclusion

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}

theorem CoefficientCase.StableLevel.arithmeticAt_largest {a : U.StableEntry}
    {x : R.SourceIndex} (h : R.ArithmeticAt q a U.byProfile x) :
    R.ArithmeticAt q a (Matching.largest U) x := by
  rcases x with x | ⟨i,x⟩
  · exact h
  · obtain ⟨W,hw,c,hc,hr,ho⟩ := h
    exact ⟨W,hw,c,hc,⟨U.byProfile,hr⟩,ho⟩

theorem CoefficientCase.IdentityAuxiliaries.arithmeticFlag_largest {a : U.StableEntry}
    {x : H.FlagIndex R K} (h : H.ArithmeticFlag R K q U.byProfile a x) :
    H.ArithmeticFlag R K q (Matching.largest U) a x := by
  rcases x with ⟨e,x⟩ | x
  · exact (K e).arithmeticAt_largest h
  · exact R.arithmeticAt_largest h

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {Y : R.LeviLists} {D : Y.Original} {C : D.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {L : H.Sources R K} (W : N.positions.Blocks L X)

/-- Ordinary integral comparisons and finite profiles on the common blocks.
All extension parameters come from the row used to form the orbit family. -/
structure Measurements (b : D.Classes) where
  element : W.selection.geometry.I b → (C.row b).J.model.Y.endoClasses (C.row b).J.places
  classes : ∀ l : W.selection.geometry.I b, ∀ i : C.family.Product b,
    (C.row b).J.model.Y.classes (C.row b).J.places ≃
      (R.indexRow (W.selection.geometry.product ⟨⟨b,l⟩,i⟩)).classes
  measured : ∀ l i, R.MeasuredAt (element l)
    (W.selection.geometry.product ⟨⟨b,l⟩,i⟩) (classes l i)
  orbital : ∀ l i k, (C.row b).J.model.Y.weighted (C.row b).J.model.top (C.row b).J.places k =
    (R.indexRow (W.selection.geometry.product ⟨⟨b,l⟩,i⟩)).orbital (classes l i k)
  normalization : ∀ e, (C.row b).U.coeff (C.row b).a (C.row b).m e =
    (iLevi ((C.row b).list.datum e).datum (C.row b).J.D.datum : ℂ)
  profiles : ∀ l, (C.row b).list.Profiles (element l)
  flags : ∀ (g : (C.row b).ι.Classes) l i, H.ArithmeticFlag R K q (C.row b).U.byProfile
    ((C.row b).J.targetEntry ((C.row b).list.lookup.symm ((C.row b).ι.selected g)) (element l))
    (W.selection.geometry.flag ⟨⟨⟨b,l⟩,g⟩,i⟩)

variable {W} {b : D.Classes}

def Measurements.orbit (Z : Measurements W b) (h : S = insert (Sum.inr q) A.V) :
    W.ArithmeticOrbit q b where
  U := (C.row b).U
  pair := (C.row b).a
  datum := (C.row b).m
  J := (C.row b).J
  level := h
  inclusion := (C.row b).ι
  element := Z.element
  classes := Z.classes
  measured := Z.measured
  orbital := Z.orbital
  list := (C.row b).list
  Y := (C.row b).T.actions
  full := N.atFlag b
  sub := N.leviCentre b
  normalization := Z.normalization
  generators l := ((C.row b).T.generators_iff _ _).mpr (Z.profiles l)
  tests g l i := H.arithmeticFlag_largest (Z.flags g l i)

end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

namespace CoefficientSystem.Resolved

variable {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}

namespace RawFamilies.IdentityFamily

open CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {P : X.RawFamilies} {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})

/-- The orbit coordinates, weights and measured rows use one and the same
global comparison at each good place of each identity case. -/
def WeylTests (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches) : Prop :=
  ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v),
    let R := D.level hi c v h
    let K := fun e => D.level hi (D.down hi c e) v (k e)
    ∃ (Y : R.LeviLists) (G : Y.Original) (C : G.Comparison v ((D.aux hi c).FlagPosition R K))
      (N : C.Normalization) (W : N.positions.Blocks (D.sources hi c v h k) X),
      Submodule.span ℂ (W.familyTests v (D.testLaws hi c v h k transferRows (hm c.member))
        (D.stability hi c v h transferRows)) = ⊤ ∧
      ∀ b, Nonempty (Measurements W b)

theorem orbits_of_weyl (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches)
    (ht : D.WeylTests hi hm) : D.OrbitTests hi hm := by
  intro B a c
  filter_upwards [ht c] with v hv
  intro h k
  obtain ⟨Y,G,C,N,W,hW,hZ⟩ := hv h k
  refine ⟨N.positions,W,hW,⟨N.orders⟩,fun b => ?_⟩
  obtain ⟨Z⟩ := hZ b
  exact ⟨Z.orbit (congrArg (insert (Sum.inr v)) c.places.symm)⟩

end RawFamilies.IdentityFamily

namespace InductiveData

variable (T : X.InductiveData.{s,z} hl hr)

theorem simultaneous_of_weyl (hs : M.Inputs) (hc : ConjugacyMeasureStatement.{0})
    (hm : UnipotentInducedMeasureStatement.{0,0,0,0,0})
    (hint : UnipotentInterpolationStatement.{0,0,0})
    (ht : ∀ n ih, (T.family n ih).WeylTests unipotentInduction
      (fun hb => (T.shifts n ih hb).transfer)) :
    (∃! b, M.IsSolution b) ∧ ∀ b, M.IsSolution b → ∀ i : ↥M.settings,
      (M.families i (b i)).UnipotentComparison ∧ (M.families i (b i)).EllipticComparison :=
  T.simultaneous_of_orbits hs hc hm hint fun n ih =>
    (T.family n ih).orbits_of_weyl unipotentInduction (fun hb => (T.shifts n ih hb).transfer)
      (ht n ih)

end InductiveData
end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
