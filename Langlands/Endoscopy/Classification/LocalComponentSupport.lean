import Langlands.Endoscopy.Classification.LocalAubertRank

/-! # Supporting Levis from a constituent on the identity component -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet _root_.CategoryTheory SmoothRep Aubert.General Aubert.General.RationalPointFamily
open MeasureTheory GroupScheme
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a t
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

namespace LocalGroup.RationalChart
variable (D : RationalChart k) {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.identity)
    (m : Measure D.X) [m.IsHaarMeasure]
    (V : SmoothRep.{0,g,max (a+1) r} ℂ L.identity)
    (hV : V.IsIrreducible)

/-- The connected label obtained by transporting a simple constituent
of the restriction to the rational points. -/
def componentLabel (hV : V.IsIrreducible) : (D.group m).Irr.{a,max (a+1) r} := by
  let A := SmoothRep.pullback e V
  have ha : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ e).mpr hV
  let c := irreducibleIsoClass A ha
  exact ⟨c, (D.system.{a,r} m).adm _
    (hasFiniteLength_of_isIrreducible c.exists_eq.choose_spec.choose)⟩

theorem componentLabel_iso :
    Nonempty ((D.group m).model (D.componentLabel e m V hV) ≅ SmoothRep.pullback e V) := by
  let c := (D.componentLabel e m V hV).val
  exact (irreducibleIsoClass_eq_iff c.exists_eq.choose_spec.choose
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr hV)).mp
      c.exists_eq.choose_spec.choose_spec

theorem componentLabel_occurs {A : SmoothRep.{0,g,max (a+1) r} ℂ L.identity}
    (j : V ⟶ A) (hj : j ≠ 0) :
    IsSubquotient ((D.group m).model (D.componentLabel e m V hV)) (SmoothRep.pullback e A) := by
  have : Representation.IsIrreducible V.representation := hV
  have inj : Function.Injective (SmoothRep.hom j) := by
    refine (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom j)).resolve_right
      fun h0 => hj ?_
    rw [← SmoothRep.ofHom_hom j, h0]
    rfl
  obtain ⟨b⟩ := D.componentLabel_iso e m V hV
  exact isSubquotient_iff_exists.mpr
    ⟨SmoothRep.pullback e V, (pullbackFunctor e).map j, b.inv, inj,
      (equivOfIso b.symm).surjective⟩

/-- The cuspidal series on the literal pullback of the constituent. -/
def ComponentSeries (J : Finset D.Roots) : Prop :=
  let C := D.system.{a,r} m
  IsInCuspidalSeries.{a,a,max (a+1) r} C.P C.M C.U C.h C.closed J (C.hM J) (C.hL J)
    (SmoothRep.pullback e V)

theorem componentSeries_support :
    D.ComponentSeries e m V ((D.system.{a,r} m).support (D.componentLabel e m V hV)) := by
  let τ := D.componentLabel e m V hV
  obtain ⟨_, ρ, hρ, hcusp, S, T, ⟨h⟩⟩ :=
    ((D.system.{a,r} m).series _ τ.val.exists_eq.choose_spec.choose).choose_spec
  obtain ⟨b⟩ := D.componentLabel_iso e m V hV
  exact ⟨(isIrreducible_comp_continuousMulEquiv_iff _ e).mpr hV,
    ρ, hρ, hcusp, S, T, ⟨b.symm ≪≫ h⟩⟩

theorem componentSeries_card {J : Finset D.Roots} (h : D.ComponentSeries e m V J) :
    ((D.system.{a,r} m).support (D.componentLabel e m V hV)).card = J.card := by
  obtain ⟨hπ, σ, hs, cs, es⟩ := D.componentSeries_support e m V hV
  obtain ⟨_, τ, ht, ct, et⟩ := h
  obtain ⟨hN, hZ⟩ := rationalWeylComparison k D.G D.reductive D.T D.i D.maximal
  obtain ⟨n, _, hn, _⟩ := rationalCuspidalSupportAssociation.{a,r} k D.G D.reductive D.T
    D.i D.maximal D.ν D.generic standardCocharacter standardLeviIntersection
    (relativeRootSystem k D.G D.reductive D.T D.i D.maximal) hN hZ
    (canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic)
    (canonicalStandardLevi_isClosed D.i D.ν) (SmoothRep.pullback e V) hπ
    _ J σ τ hs cs ht ct es et
  exact rootAssociation_card_eq D.i D.ν hN hZ hn

end LocalGroup.RationalChart

namespace PacketTable.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (a+1) r,o} K} (T : B.Operators k)
    {G : B.C.G} (h : B.C.kind G = .evenO) (π : B.S.Irr G)
    (D : LocalGroup.RationalChart k) (e : D.X ≃ₜ* (B.Y.group G).identity)
    (m : Measure D.X) [m.IsHaarMeasure]
    (V : SmoothRep.{0,g,max (a+1) r} ℂ (B.Y.group G).identity) (hV : V.IsIrreducible)

theorem supports_of_component {R : Type t} [Fintype R]
    (j : V ⟶ restrictSubgroup (B.Y.group G).identity ((B.Y.group G).model π)) (hj : j ≠ 0)
    (b : R ≃ D.Roots) (I : Finset R)
    (series : D.ComponentSeries e m V (I.map b.toEmbedding))
    (hr : (T.full G h).rank π = LocalGroup.ConnectedSystem.exponent D.centerRank I) :
    T.Supports G π (D.standardLevi ((D.system.{a,r} m).support (D.componentLabel e m V hV))) := by
  refine Supports.full h D e m _ (D.componentLabel_occurs e m V hV j hj) ?_
  rw [hr]
  change LocalGroup.ConnectedSystem.exponent D.centerRank I =
    LocalGroup.ConnectedSystem.exponent D.centerRank
      ((D.system.{a,r} m).support (D.componentLabel e m V hV))
  unfold LocalGroup.ConnectedSystem.exponent
  rw [Fintype.card_congr b, D.componentSeries_card e m V hV series, Finset.card_map]

end PacketTable.Operators
end Langlands.Endoscopy.Classification
