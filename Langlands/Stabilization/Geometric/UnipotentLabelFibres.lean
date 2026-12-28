import Langlands.Stabilization.Geometric.UnipotentOrbitPositions

/-! The stable labels at a prescribed position, before evaluating any coefficients. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {p : A.ζ.Part A.V}

namespace Enlargement

variable (Y : A.Enlargement S) (L : Y.atLevel.LowerFamilies) (q : A.ζ.Part S)
    (e : Option Y.C.proper.reps.Index)

/-- The image has the prescribed part and splits across the two sets of places. -/
def Splits (d : ↥(Y.sourceCase L e).D.Δ) : Prop :=
  ∃ x k, Y.sourceImage L e d = some (Y.I.productE x k) ∧ (Y.I.productE x k).1 = q

/-- Retain only the original stable label. In particular, distinct labels
with equal image can be retained separately. -/
def labelSet : Set ↥(Y.sourceCase L e).D.Δ :=
  {d | (Y.sourceCase L e).G.toMultipleGroup.IsQuasiSplit ∧
    d.val ∈ (Y.sourceCase L e).C.Δell ∧ (Y.sourceCase L e).D.admissibleΔE d.val ∧
    Y.Splits L q e d}

theorem mem_labelSet (hq : A.ζ.IsUnipotentPart S q)
    (ht : ∀ i, (Y.C.proper.aux i).ToralImages) (d : ↥(Y.sourceCase L e).D.Δ) :
    d ∈ Y.labelSet L q e ↔ (Y.sourceCase L e).G.toMultipleGroup.IsQuasiSplit ∧
      d.val ∈ (Y.sourceCase L e).C.Δell ∧ Y.Splits L q e d := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,?_⟩
  rintro ⟨h,he,x,k,hi,hp⟩
  refine ⟨h,he,?_,x,k,hi,hp⟩
  apply DistributionBasis.admissibleΔE_of_identity
  have hx : A.ζ.IsUnipotentPart S (Y.I.productE x k).1 := hp.symm ▸ hq
  cases e with
  | none =>
    have hd : d.val = Y.I.productE x k := Option.some.inj hi
    change A.ζ.IsUnipotentPart S d.val.1
    rw [hd]
    exact hx
  | some i => exact ((ht i).preservesIdentity d _ hi).mpr hx

theorem mem_labelSet_none (hq : A.ζ.IsUnipotentPart S q) (d : ↥Y.D.Δ) :
    d ∈ Y.labelSet L q none ↔ Y.atLevel.G.toMultipleGroup.IsQuasiSplit ∧
      d.val ∈ Y.atLevel.C.Δell ∧ d.val.1 = q ∧ d.val ∈ Set.range (Function.uncurry Y.I.productE) := by
  constructor
  · rintro ⟨h,he,_,x,k,hi,hp⟩
    have hd : d.val = Y.I.productE x k := Option.some.inj hi
    exact ⟨h,he,(congrArg Sigma.fst hd).trans hp,(x,k),hd.symm⟩
  · rintro ⟨h,he,hp,⟨x,k⟩,hx⟩
    change Y.I.productE x k = d.val at hx
    refine ⟨h,he,?_,x,k,congrArg some hx.symm,(congrArg Sigma.fst hx).trans hp⟩
    apply DistributionBasis.admissibleΔE_of_identity
    change A.ζ.IsUnipotentPart S d.val.1
    rw [hp]
    exact hq

def atLabel (d : ↥(Y.labelSet L q e)) : StableLeviLabel.{u,v,w,r} F S where
  B := Y.sourceCase L e
  places := by cases e <;> rfl
  quasi := d.property.1
  δ := d.val
  elliptic := d.property.2.1
  admissible := d.property.2.2.1

private theorem exists_parameter (d : ↥(Y.labelSet L q e)) :
    ∃ a : Y.Parameter L q, a.datum = e ∧ a.stableLabel = Y.atLabel L q e d := by
  obtain ⟨x,k,hi,hp⟩ := d.property.2.2.2
  generalize hx : Y.I.productE x k = y at hi hp
  obtain ⟨q',j⟩ := y
  change q' = q at hp
  subst q'
  exact ⟨⟨e,d.property.1,d.val,d.property.2.1,d.property.2.2.1,j,hi,x,k,hx⟩,rfl,rfl⟩

def fromLabel (d : ↥(Y.labelSet L q e)) : Y.Parameter L q :=
  (Y.exists_parameter L q e d).choose

theorem fromLabel_spec (d : ↥(Y.labelSet L q e)) :
    (Y.fromLabel L q e d).datum = e ∧ (Y.fromLabel L q e d).stableLabel = Y.atLabel L q e d :=
  (Y.exists_parameter L q e d).choose_spec

theorem fromLabel_injective : Function.Injective (Y.fromLabel L q e) := by
  intro a b h
  have he : Y.atLabel L q e a = Y.atLabel L q e b :=
    (Y.fromLabel_spec L q e a).2.symm.trans
      ((congrArg Parameter.stableLabel h).trans (Y.fromLabel_spec L q e b).2)
  have hd := (Sigma.mk.inj (congrArg StableLeviLabel.coordinate he)).2
  exact Subtype.ext (Subtype.ext (eq_of_heq hd))

theorem fromLabel_surj (a : Y.Parameter L q) (ha : a.datum = e) :
    ∃ d, Y.fromLabel L q e d = a := by
  subst e
  let d : ↥(Y.labelSet L q a.datum) := ⟨a.label,a.quasi,a.elliptic,a.admissible,
    a.original,a.added,a.image.trans (congrArg some a.product.symm),congrArg Sigma.fst a.product⟩
  obtain ⟨h,he⟩ := Y.fromLabel_spec L q a.datum d
  exact ⟨d,Parameter.ext h (Sigma.mk.inj (congrArg StableLeviLabel.coordinate he)).2⟩

end Enlargement

namespace StableLevel.Sources

variable {R : StableLevel A p S} (L : R.Sources) (z : R.Position)

abbrev Fibre := ↥((R.X.atLevi z.1).labelSet (L.lowerAt z.1) (R.partAt z.1) z.2)

def fibreLabel (d : L.Fibre z) : StableLeviLabel.{u,v,w,r} F S :=
  (R.X.atLevi z.1).atLabel (L.lowerAt z.1) (R.partAt z.1) z.2 d

private def insertLabel (d : L.Fibre z) : {a : L.Parameter // L.position a = z} :=
  ⟨⟨z.1,(R.X.atLevi z.1).fromLabel (L.lowerAt z.1) (R.partAt z.1) z.2 d⟩,
    congrArg (Sigma.mk z.1) ((R.X.atLevi z.1).fromLabel_spec _ _ _ d).1⟩

def fibreEquiv : L.Fibre z ≃ {a : L.Parameter // L.position a = z} :=
  Equiv.ofBijective (L.insertLabel z) (by
    constructor
    · intro d d' h
      exact (R.X.atLevi z.1).fromLabel_injective (L.lowerAt z.1) (R.partAt z.1) z.2
        (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
    · rintro ⟨⟨M,a⟩,rfl⟩
      obtain ⟨d,h⟩ := (R.X.atLevi M).fromLabel_surj (L.lowerAt M) (R.partAt M) a.datum a rfl
      exact ⟨d,Subtype.ext (congrArg (Sigma.mk M) h)⟩)

theorem fibre_label (d : L.Fibre z) :
    (L.fibreEquiv z d).val.2.stableLabel = L.fibreLabel z d :=
  ((R.X.atLevi z.1).fromLabel_spec (L.lowerAt z.1) (R.partAt z.1) z.2 d).2

variable (M : WithTop R.L.Index)

def residualFibreEquiv : L.Fibre ⟨M,none⟩ ≃ {a : L.ResidualParameter // a.val.1 = M} :=
  (L.fibreEquiv ⟨M,none⟩).trans {
    toFun := fun x => by
      rcases x with ⟨⟨N,a⟩,h⟩
      obtain rfl : N = M := (Sigma.mk.inj h).1
      exact ⟨⟨⟨N,a⟩,eq_of_heq (Sigma.mk.inj h).2⟩,rfl⟩
    invFun := fun x => by
      rcases x with ⟨a,rfl⟩
      exact ⟨a.val,congrArg (Sigma.mk a.val.1) a.property⟩
    left_inv := by
      rintro ⟨⟨N,a⟩,h⟩
      obtain rfl : N = M := (Sigma.mk.inj h).1
      rfl
    right_inv := by
      rintro ⟨⟨⟨N,a⟩,h⟩,rfl⟩
      rfl }

theorem residualFibre_label (d : L.Fibre ⟨M,none⟩) :
    (L.residualFibreEquiv M d).val.val.2.stableLabel = L.fibreLabel ⟨M,none⟩ d := by
  rw [← L.fibre_label]
  unfold residualFibreEquiv
  rw [Equiv.trans_apply]
  generalize L.fibreEquiv ⟨M,none⟩ d = x
  rcases x with ⟨⟨N,a⟩,h⟩
  obtain rfl : N = M := (Sigma.mk.inj h).1
  rfl

end StableLevel.Sources

namespace IdentityAuxiliaries.Sources

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} (L : H.Sources R K)

/-- The distinguished group can occur only in the quasi-split case. -/
abbrev FlagFibre : H.FlagPosition R K → Type u
  | .inl ⟨e,M⟩ => (L.aux e).Fibre ⟨M,none⟩
  | .inr M => {_d : L.base.Fibre ⟨M,none⟩ // A.G.toMultipleGroup.IsQuasiSplit}

def flagFibreLabel : ∀ z, L.FlagFibre z → StableLeviLabel.{u,v,w,r} F S
  | .inl ⟨e,M⟩, d => (L.aux e).fibreLabel ⟨M,none⟩ d
  | .inr M, d => L.base.fibreLabel ⟨M,none⟩ d.val

def flagFibreEquiv : ∀ z, L.FlagFibre z ≃ {a : L.FlagParameter // L.position a = z}
  | .inl ⟨e,M⟩ => ((L.aux e).residualFibreEquiv M).trans {
      toFun x := ⟨.inl ⟨e,x.val⟩,congrArg (fun N => Sum.inl (Sigma.mk e N)) x.property⟩
      invFun := fun x => by
        rcases x with ⟨⟨f,a⟩|a,h⟩
        · obtain rfl : f = e := (Sigma.mk.inj (Sum.inl.inj h)).1
          exact ⟨a,eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩
        · cases h
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨f,a⟩|a,h⟩
        · obtain rfl : f = e := (Sigma.mk.inj (Sum.inl.inj h)).1
          rfl
        · cases h }
  | .inr M => ((L.base.residualFibreEquiv M).subtypeEquiv
      (p := fun _ => A.G.toMultipleGroup.IsQuasiSplit)
      (q := fun _ => A.G.toMultipleGroup.IsQuasiSplit) (fun _ => Iff.rfl)).trans {
      toFun x := ⟨.inr ⟨x.val.val,x.property⟩,congrArg Sum.inr x.val.property⟩
      invFun := fun x => by
        rcases x with ⟨⟨f,a⟩|a,h⟩
        · cases h
        · exact ⟨⟨a.val,Sum.inr.inj h⟩,a.property⟩
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨f,a⟩|a,h⟩
        · cases h
        · rfl }

theorem flagFibre_label (z : H.FlagPosition R K) (d : L.FlagFibre z) :
    L.stableLabel (L.flagFibreEquiv z d).val = L.flagFibreLabel z d := by
  rcases z with ⟨e,M⟩|M
  · exact (L.aux e).residualFibre_label M d
  · exact L.base.residualFibre_label M d.val

end IdentityAuxiliaries.Sources
end Langlands.Stabilization.Geometric.CoefficientCase
