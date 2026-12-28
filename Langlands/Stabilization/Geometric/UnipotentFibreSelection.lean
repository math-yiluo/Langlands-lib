import Langlands.Stabilization.Geometric.UnipotentFibreAlignment

/-! # Selecting the visible part of the common stable label family -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.CoefficientCase.IdentityAuxiliaries.OrbitPositions

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {X : M.Resolved} {D : H.OrbitPositions R K} {L : H.Sources R K}

/-- The product expansion only sees labels with a transfer image. The
flag expansion retains the entire stable family. Selection is independent
of the multiplicity coordinate of the Levi orbit. -/
structure FibreSelection (D : H.OrbitPositions R K) (L : H.Sources R K) (X : M.Resolved) where
  I : D.E.Class → Type
  reference : ∀ b, I b × D.E.Label b → StableLeviLabel.{0,0,0,0} F S
  keep : ∀ b, Set (I b)
  marked : ∀ b (i : ↥(keep b)) l, StableLeviLabel.Related X (reference b (i.val,l))
    (reference b (i.val,D.E.label b))
  product : ∀ z : D.E.LeviPositions, StableLeviLabel.Matching X
    (fun a : {a : I z.1 × D.E.Label z.1 // a.1 ∈ keep z.1} => reference z.1 a.val)
    (L.base.fibreLabel (D.levi z))
  flag : ∀ z : D.E.GroupPositions, StableLeviLabel.Matching X (reference z.1.1)
    (L.flagFibreLabel (D.group z))

namespace FibreSelection

variable (W : D.FibreSelection L X)

def select (b : D.E.Class) : ↥(W.keep b) × D.E.Label b ≃
    {a : W.I b × D.E.Label b // a.1 ∈ W.keep b} where
  toFun a := ⟨(a.1.val,a.2),a.1.property⟩
  invFun a := (⟨a.val.1,a.property⟩,a.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def products (z : D.E.LeviPositions) : ↥(W.keep z.1) × D.E.Label z.1 ≃
    {a : L.base.Parameter // L.base.position a = D.levi z} :=
  ((W.select z.1).trans (W.product z).index).trans (L.base.fibreEquiv (D.levi z))

def flags (z : D.E.GroupPositions) : W.I z.1.1 × D.E.Label z.1.1 ≃
    {a : L.FlagParameter // L.position a = D.group z} :=
  (W.flag z).index.trans (L.flagFibreEquiv (D.group z))

def labels : D.Labels L where
  I b := ↥(W.keep b)
  product z := (W.products z).toEmbedding
  flag z := ((W.select z.1.1).toEmbedding.trans (Function.Embedding.subtype _)).trans
    (W.flags z).toEmbedding

private theorem to_base (b : D.E.Class) (i : ↥(W.keep b)) (l : D.E.Label b) :
    StableLeviLabel.Related X (W.reference b (i.val,l))
      (W.labels.products ⟨⟨b,i⟩,D.E.productBase b⟩).2.stableLabel := by
  let z : D.E.LeviPositions := ⟨b,(D.E.productBase b).2⟩
  apply (W.marked b i l).trans
  change StableLeviLabel.Related X _ (L.base.fibreEquiv (D.levi z)
    ((W.product z).index (W.select b (i,D.E.label b)))).val.2.stableLabel
  rw [L.base.fibre_label]
  exact (W.product z).forward (W.select b (i,D.E.label b))

theorem aligned : W.labels.Aligned X where
  products := by
    rintro ⟨b,i⟩ ⟨l,w⟩
    let z : D.E.LeviPositions := ⟨b,w⟩
    change StableLeviLabel.Related X (L.base.fibreEquiv (D.levi z)
      ((W.product z).index (W.select b (i,l)))).val.2.stableLabel _
    rw [L.base.fibre_label]
    exact ((W.product z).backward _).trans (W.to_base b i l)
  flags := by
    rintro ⟨⟨b,i⟩,g⟩ ⟨l,w⟩
    let z : D.E.GroupPositions := ⟨⟨b,g⟩,w⟩
    change StableLeviLabel.Related X (L.stableLabel (L.flagFibreEquiv (D.group z)
      ((W.flag z).index (i.val,l))).val) _
    rw [L.flagFibre_label]
    exact ((W.flag z).backward _).trans (W.to_base b i l)

def geometry : SourceGeometry X L := W.labels.geometry W.aligned

theorem product_mem (a : R.SourceIndex) : a ∈ Set.range W.geometry.product ↔
    L.base.position (L.base.parameters a) ∈ Set.range D.levi := by
  rw [geometry, W.labels.product_mem W.aligned]
  constructor
  · rintro ⟨z,i,he⟩
    exact ⟨z, (W.products z i).property.symm.trans (congrArg L.base.position he)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi⟩ := (W.products z).surjective ⟨L.base.parameters a,hz.symm⟩
    exact ⟨z,i,congrArg Subtype.val hi⟩

/-- The actual flag index before imposing visibility. -/
def flagAt (z : D.E.GroupPositions) (i : W.I z.1.1) (l : D.E.Label z.1.1) : H.FlagIndex R K :=
  L.flagParameters.symm (W.flags z (i,l)).val

theorem flagAt_position (z : D.E.GroupPositions) (i : W.I z.1.1) (l : D.E.Label z.1.1) :
    L.position (L.flagParameters (W.flagAt z i l)) = D.group z := by
  rw [flagAt,Equiv.apply_symm_apply]
  exact (W.flags z _).property

theorem flagAt_mem (z : D.E.GroupPositions) (i : W.I z.1.1) (l : D.E.Label z.1.1) :
    W.flagAt z i l ∈ Set.range W.geometry.flag ↔ i ∈ W.keep z.1.1 := by
  rw [geometry, W.labels.flag_mem W.aligned,flagAt,Equiv.apply_symm_apply]
  constructor
  · rintro ⟨y,⟨j,k⟩,he⟩
    have hz := D.group.injective (((W.flags y (j.val,k)).property.symm.trans
      (congrArg L.position he)).trans (W.flags z (i,l)).property)
    subst y
    have hij := congrArg Prod.fst ((W.flags z).injective
      (show W.flags z (j.val,k) = W.flags z (i,l) from Subtype.ext he))
    exact (show j.val = i from hij) ▸ j.property
  · exact fun h => ⟨z,(⟨i,h⟩,l),rfl⟩

/-- The omitted flags are exactly those off the classified positions and
those over a classified position whose stable index was discarded. -/
theorem outside_flag (a : H.FlagIndex R K) : a ∉ Set.range W.geometry.flag ↔
    L.position (L.flagParameters a) ∉ Set.range D.group ∨
    ∃ (z : D.E.GroupPositions) (i : W.I z.1.1) (l : D.E.Label z.1.1),
      i ∉ W.keep z.1.1 ∧ W.flagAt z i l = a := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr ?_
    intro hn
    obtain ⟨z,hz⟩ := not_not.mp hn
    obtain ⟨⟨i,l⟩,he⟩ := (W.flags z).surjective ⟨L.flagParameters a,hz.symm⟩
    have ha : W.flagAt z i l = a := (congrArg L.flagParameters.symm
      (congrArg Subtype.val he)).trans (L.flagParameters.symm_apply_apply a)
    exact ⟨z,i,l,fun hi => h (ha ▸ (W.flagAt_mem z i l).mpr hi),ha⟩
  · rintro (h | ⟨z,i,l,hi,rfl⟩)
    · rw [geometry,W.labels.flag_mem W.aligned]
      rintro ⟨z,i,he⟩
      exact h ⟨z,(W.labels.flag z i).property.symm.trans (congrArg L.position he)⟩
    · exact mt (W.flagAt_mem z i l).mp hi

end FibreSelection
end Langlands.Stabilization.Geometric.CoefficientCase.IdentityAuxiliaries.OrbitPositions
