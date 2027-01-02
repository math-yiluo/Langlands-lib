import Langlands.Stabilization.Geometric.VisibleProductRows

/-! # Arithmetic weights and lifts of the outer action on extensions -/
noncomputable section
open Langlands.Global
open scoped Classical Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient CoefficientCase
open CoefficientCase.IdentityAuxiliaries UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace ArithmeticRow.Inclusion.Enumeration

variable {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {J : ArithmeticRow A B q U a m} {ι : J.Inclusion} (L : ι.Enumeration (U.Ext a m))

/-- Normalization on the actual ambient and Levi data in the list. -/
def HasWeights : Prop := ∀ e, U.coeff a m e = (iLevi (L.datum e).datum J.D.datum : ℂ)

def translate (u : ι.Outer) : Equiv.Perm (U.Ext a m) :=
  L.lookup.trans ((ι.action u).trans L.lookup.symm)

theorem lookup_translate (u : ι.Outer) (e : U.Ext a m) :
    L.lookup (L.translate u e) = ι.action u (L.lookup e) :=
  L.lookup.apply_symm_apply _

theorem moved_iff (x : ι.stabilizer) (e f : U.Ext a m) :
    (L.lookup e).val.move x.val = (L.lookup f).val ↔
      L.translate (QuotientGroup.mk' ι.inner x) e = f := by
  rw [← ι.action_mk,← L.lookup_translate]
  exact ⟨fun h => L.lookup.injective (Subtype.ext h),fun h => by rw [h]⟩

theorem weight_of_move (h : L.HasWeights) (x : ι.stabilizer) (e f : U.Ext a m)
    (hx : (L.lookup e).val.move x.val = (L.lookup f).val) : U.coeff a m e = U.coeff a m f := by
  have horder := ExtensionMark.order_move J.ambientL (L.lookup e).val ⟨x.val,x.property.1⟩
  change ExtensionMark.order _ ((L.lookup e).val.move x.val).group = _ at horder
  rw [hx] at horder
  change barredCentreOrder (L.datum f).datum = barredCentreOrder (L.datum e).datum at horder
  rw [h e,h f]
  simp only [iLevi,(L.incidence e).1,(L.incidence f).1,ite_true,horder]

/-- Lift each nonidentity outer element once. No check is needed for an
inner lift of the identity. -/
def outerGenerators (h : L.HasWeights) : L.Generators where
  s := Quotient.out '' {u : ι.Outer | u ≠ 1}
  generates := by
    apply top_unique
    intro u _
    by_cases hu : u = 1
    · exact hu.symm ▸ Subgroup.one_mem _
    exact Subgroup.subset_closure ⟨u.out,⟨u,hu,rfl⟩,Quotient.out_eq u⟩
  weight x _ := L.weight_of_move h x

theorem outerGenerators_finite [Finite ι.Outer] (h : L.HasWeights) :
    (L.outerGenerators h).s.Finite :=
  (Set.toFinite {u : ι.Outer | u ≠ 1}).image _

theorem outer_transport_iff (h : L.HasWeights) (l : J.model.Y.endoClasses J.places) :
    (L.outerGenerators h).Transport l ↔
      ∀ u : ι.Outer, u ≠ 1 → ∀ e, ∃ Z : ArithmeticMatching q U,
        Z.rel (J.targetEntry e l) (J.targetEntry (L.translate u e) l) := by
  constructor
  · intro ht u hu e
    apply ht u.out ⟨u,hu,rfl⟩ e _
    rw [L.moved_iff,show QuotientGroup.mk' ι.inner u.out = u from Quotient.out_eq u]
  · rintro ht _ ⟨u,hu,rfl⟩ e f hx
    rw [L.moved_iff,show QuotientGroup.mk' ι.inner u.out = u from Quotient.out_eq u] at hx
    subst f
    exact ht u hu e

end ArithmeticRow.Inclusion.Enumeration

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    (N : C.Normalization) (b : G.Classes)

theorem representativeWeights (h : (C.row b).list.HasWeights) : N.RepresentativeWeights b := by
  intro g
  let e := (C.row b).list.representative g
  have he : (C.row b).list.lookup e = (C.row b).ι.selected g :=
    (C.row b).list.lookup.apply_symm_apply _
  rw [h e,(C.row b).T.actions.coefficient,(C.row b).T.classify_eq_lookup,he,
    (C.row b).ι.classify_selected]
  exact congrArg₂ (fun x y : ℕ => (x : ℂ) / y)
    ((N.sub (C.relative b).base.1).order_eq _ (N.leviCentre b))
    (N.full.order_eq _ (N.groupCentre b g))

namespace ProductLevels.Changes

variable {N} {J : Fibres (C := C) L X} {ht : H.TestLaws R K}
    {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    {D : ProductLevels N J} (Z : D.Changes ht hs) (O : G.OrbitalAction)

local notation "baseAt" => reference (C := C)

theorem references_of_factors
    (h : (C.row b).list.HasWeights) (hw : ∀ w, Z.FullTransport O b w)
    (e : (C.row b).J.model.Y.classes (C.row b).J.places ≃ R.boundedAt (C.relative b).base.1)
    (ho : ∀ k, (C.row b).J.model.Y.weighted (C.row b).J.model.top (C.row b).J.places k =
      R.orbitalAt (C.relative b).base.1 (e k))
    (hf : ∀ i : ↥(product N J (baseAt b)).visible,
      ∃ l : (C.row b).J.model.Y.endoClasses (C.row b).J.places,
      (∀ k, (C.row b).J.model.Y.transferFactor _ l k =
        (R.X.atLevi (C.relative b).base.1).I.transferRow
          ((product N J (baseAt b)).visibleParts i).2 (e k)) ∧
      (∀ u : (C.row b).ι.Outer, u ≠ 1 → ∀ d, ∃ T : ArithmeticMatching q (C.row b).U,
        T.rel ((C.row b).J.targetEntry d l) ((C.row b).J.targetEntry ((C.row b).list.translate u d) l)) ∧
      ∀ (g : (C.row b).ι.Classes) w, Z.pullbacks.FlagComparison ⟨⟨b,g⟩,w⟩ i.val
        ((C.row b).J.targetEntry ((C.row b).list.representative g) l)) :
    Z.pullbacks.References O b := by
  apply references_of_full O (N.representativeWeights b h) ((C.row b).list.outerGenerators h) hw
  intro i
  obtain ⟨l,hl,hu,hg⟩ := hf i
  exact ⟨Coordinate.of_factors Z b i _ l e hl ho (((C.row b).list.outer_transport_iff h l).mpr hu) hg⟩

end ProductLevels.Changes
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization
end Langlands.Stabilization.Geometric
