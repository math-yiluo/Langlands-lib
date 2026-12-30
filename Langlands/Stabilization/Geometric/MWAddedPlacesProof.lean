import Langlands.Stabilization.Geometric.MWAddedPlaces

/-! # Applying the local comparison at the added places -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open Langlands.Stabilization.Descent.GeometricCoefficients.Input

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    {M G : Setting F} {D : M.Datum} {R : Realization D}
    {Z : GlobalCentralTorus M.G} {ζ : Z.Character} {T : TransferSetup R ζ}
    {X : UnramifiedLeviSystem.{0,0,0}} {p : X.Pair} {m : X.Datum p}

namespace UnramifiedLeviSystem.AddedModel

variable (A : X.AddedModel p m G T V W)

private theorem all_sites (q : A.Y.Place) : q ∈ A.Y.addedSet A.site := by
  exact Finset.mem_map.mpr ⟨A.site q, Finset.mem_attach _ _, A.site.symm_apply_apply q⟩

private theorem nonempty (h : V ⊂ W) : (A.Y.addedSet A.site).Nonempty := by
  obtain ⟨v, hv, hn⟩ := Finset.exists_of_ssubset h
  cases v with
  | inl w => exact (hn (A.admissible.infinite_mem w)).elim
  | inr v =>
    have hx : v ∈ added V W := Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨hv, hn⟩)
    exact ⟨_, A.all_sites (A.site.symm ⟨v, hx⟩)⟩

include A in
private theorem ramified_iff : X.DatumRamified p m ↔ ¬ M.IsUnramifiedOutside D V := by
  rw [A.ramified]
  constructor
  · rintro ⟨q, hq⟩ hv
    exact hq (hv _ (Langlands.Stabilization.Descent.GeometricCoefficients.Input.outside (A.site q)))
  intro hv
  by_contra! hall
  apply hv
  intro v hn
  by_cases hw : (Sum.inr v : Place F) ∈ W
  · let w : ↥(added V W) := ⟨v, Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨hw, hn⟩)⟩
    simpa only [Equiv.apply_symm_apply] using hall (A.site.symm w)
  exact A.outside v hw

private def single (h : ∀ v, A.FundamentalAt v) (L : A.Y.Levi) (q : A.Y.Place) :
    A.Y.SingleInputs L q where
  regular := Set.range (A.rows q).index
  ramified := ¬ M.IsUnramifiedAt D (A.site q).val
  germ hg := (A.rows q).germ L (fun b => hg _ ⟨b, rfl⟩)
  fundamental hu := by
    rintro _ ⟨b, rfl⟩
    have he := h (A.site q) (not_not.mp hu)
    dsimp only at he
    rw [Equiv.symm_apply_apply] at he
    exact he L b
  endoscopic_eq_zero hr := (A.rows q).zero hr L
  twist := (A.rows q).twist
  weighted_twist hr := (A.rows q).invariant hr L
  factor_twist := by
    rintro hr _ ⟨b, rfl⟩
    exact (A.rows q).factor hr b

private def localModel (h : V ⊂ W) (all : ∀ v, A.FundamentalAt v) :
    X.LocalModel.{0,0,0,0,0,0} p m where
  model := A.Y
  top := A.top
  places := A.Y.addedSet A.site
  nonempty := A.nonempty h
  toDatum := A.toDatum
  toDatum_surjective := A.onto
  transferred_eq := A.transferred
  endoscopic_eq := A.endoscopic
  weightedSplits := A.weightedSplits
  endoscopicSplits := A.endoscopicSplits
  inputs := A.single all

end UnramifiedLeviSystem.AddedModel

theorem mwAddedPlaces : MWAddedPlacesStatement := by
  intro prop F _ _ M G D R Z ζ T V W Vfund h X p m A good extra
  have all (v : ↥(added V W)) : A.FundamentalAt v := by
    by_cases hv : Sum.inr v.val ∈ Vfund
    · exact extra v hv
    exact good v hv
  let B := A.localModel h all
  have eq := (prop X).2.2.2.1 p m B
  refine ⟨⟨B, rfl, A.all_sites⟩, A.ramified_iff, eq, ?_⟩
  exact fun hr l => (eq l).trans ((prop X).2.2.2.2 p m (A.ramified_iff.mpr hr) l)

end Langlands.Stabilization.Geometric
