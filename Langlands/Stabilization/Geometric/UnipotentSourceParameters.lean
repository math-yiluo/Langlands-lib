import Langlands.Stabilization.Geometric.UnipotentRestrictionColumns

/-! Parametrize potential product sources by the stable labels of the enlarged groups. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S) (L : Y.atLevel.LowerFamilies) {q : A.ζ.Part S}

/-- The distinguished case has no proper datum. -/
def sourceCase : Option Y.C.proper.reps.Index → CoefficientCase.{u,v,w,r} F
  | none => Y.atLevel
  | some e => Y.atLevel.auxiliary e (L.C e)

def sourceImage : ∀ e, ↥(Y.sourceCase L e).D.Δ → Option Y.D.ΔE
  | none, d => some d.val
  | some e, d => (Y.C.proper.aux e).image d

/-- A stable elliptic label with admissible index, including the image
coordinate and the actual factors of the image. -/
structure Parameter (q : A.ζ.Part S) where
  datum : Option Y.C.proper.reps.Index
  quasi : (Y.sourceCase L datum).G.toMultipleGroup.IsQuasiSplit
  label : ↥(Y.sourceCase L datum).D.Δ
  elliptic : label.val ∈ (Y.sourceCase L datum).C.Δell
  admissible : (Y.sourceCase L datum).D.admissibleΔE label.val
  index : Y.D.delta q
  image : Y.sourceImage L datum label = some ⟨q,index⟩
  original : A.D.ΔE
  added : Y.I.Stable
  product : Y.I.productE original added = ⟨q,index⟩

variable {Y L}

namespace Parameter

theorem ext {a b : Y.Parameter L q} (he : a.datum = b.datum) (hd : HEq a.label.val b.label.val) :
    a = b := by
  rcases a with ⟨e,h,⟨d,hd'⟩,he',ha,j,hj,x,k,hx⟩
  rcases b with ⟨e',h',⟨d',hd''⟩,he'',ha',j',hj',x',k',hx'⟩
  change e = e' at he
  subst e'
  obtain rfl : d = d' := eq_of_heq hd
  obtain rfl : j = j' := eq_of_heq (Sigma.mk.inj (Option.some.inj (hj.symm.trans hj'))).2
  have eq : (x,k) = (x',k') := Y.I.productE_injective (hx.trans hx'.symm)
  cases Prod.mk.inj eq with
  | intro h₁ h₂ => subst x'; subst k'; rfl

/-- The same stable label as a setting with its auxiliary system. -/
def stableLabel (a : Y.Parameter L q) : StableLeviLabel.{u,v,w,r} F S where
  B := Y.sourceCase L a.datum
  places := by cases a.datum <;> rfl
  quasi := a.quasi
  δ := a.label
  elliptic := a.elliptic
  admissible := a.admissible

variable (hq : A.ζ.IsUnipotentPart S q)

include hq in
theorem label_unipotent (ht : ∀ e, (Y.C.proper.aux e).ToralImages)
    (a : Y.Parameter L q) : a.label.val ∈ (Y.sourceCase L a.datum).C.Δunip := by
  rcases a with ⟨_|e,h,d,he,ha,j,hj,x,k,hx⟩
  · have hd : d.val = (⟨q,j⟩ : Y.D.ΔE) := Option.some.inj hj
    refine ⟨he,?_⟩
    change d.val ∈ Y.D.ΔEunip
    rw [hd]
    exact hq
  · exact ⟨he,((ht e).preservesIdentity d ⟨q,j⟩ hj).mpr hq⟩

/-- Form a parameter from an elliptic label and its factored transfer
image. Toral images give admissibility at the source. -/
def ofProduct (ht : ∀ e, (Y.C.proper.aux e).ToralImages)
    (e : Option Y.C.proper.reps.Index) (h : (Y.sourceCase L e).G.toMultipleGroup.IsQuasiSplit)
    (d : ↥(Y.sourceCase L e).D.Δ) (he : d.val ∈ (Y.sourceCase L e).C.Δell)
    (x : A.D.ΔE) (k : Y.I.Stable) (hi : Y.sourceImage L e d = some (Y.I.productE x k))
    (hp : (Y.I.productE x k).1 = q) : Y.Parameter L q := by
  subst q
  refine ⟨e,h,d,he,?_,_,hi,x,k,rfl⟩
  apply DistributionBasis.admissibleΔE_of_identity
  cases e with
  | none =>
    have hd : d.val = Y.I.productE x k := Option.some.inj hi
    change A.ζ.IsUnipotentPart S d.val.1
    rw [hd]
    exact hq
  | some e => exact ((ht e).preservesIdentity d _ hi).mpr hq

def source (a : Y.Parameter L q) : Y.SourceIndex q := by
  rcases a with ⟨_|e,h,d,he,ha,j,hj,x,k,hx⟩
  · have hd : d.val = (⟨q,j⟩ : Y.D.ΔE) := Option.some.inj hj
    refine .inr ⟨j,h,⟨?_,hq⟩,?_,⟨(x,k),hx⟩⟩
    · rw [← hd]; exact he
    · rw [← hd]; exact ha
  · exact .inl ⟨⟨(⟨e,d⟩,j),hj⟩,(L.uses e d).1.mpr he,ha,⟨(x,k),hx⟩⟩

end Parameter

variable (Y L)

def parameter (x : Y.SourceIndex q) : Y.Parameter L q := by
  cases x with
  | inl a =>
    exact ⟨some a.val.val.1.1,(Y.C.proper.aux a.val.val.1.1).quasiSplit,a.val.val.1.2,
      (L.uses _ _).1.mp a.property.1,a.property.2.1,a.val.val.2,a.val.property,
      (Y.indexFactors (.inl a)).1,(Y.indexFactors (.inl a)).2,a.property.2.2.choose_spec⟩
  | inr j =>
    exact ⟨none,j.property.1,⟨⟨q,j.val⟩,j.property.2.1.1.2⟩,j.property.2.1.1,
      j.property.2.2.1,j.val,rfl,(Y.indexFactors (.inr j)).1,(Y.indexFactors (.inr j)).2,
      j.property.2.2.2.choose_spec⟩

theorem parameter_label (x : Y.SourceIndex q) :
    (Y.parameter L x).stableLabel = Y.indexLabel L x := by cases x <;> rfl

theorem parameter_factors (x : Y.SourceIndex q) :
    ((Y.parameter L x).original,(Y.parameter L x).added) = Y.indexFactors x := by
  cases x <;> rfl

variable (hq : A.ζ.IsUnipotentPart S q)

/-- The datum and stable label recover a unique occurrence, including
its two product factors. -/
def sourceEquiv : Y.SourceIndex q ≃ Y.Parameter L q where
  toFun := Y.parameter L
  invFun := Parameter.source hq
  left_inv x := by cases x <;> rfl
  right_inv a := by
    rcases a with ⟨_|e,h,d,he,ha,j,hj,x,k,hx⟩
    · have hd : d.val = (⟨q,j⟩ : Y.D.ΔE) := Option.some.inj hj
      exact Parameter.ext rfl (heq_of_eq hd.symm)
    · exact Parameter.ext rfl HEq.rfl

end Langlands.Stabilization.Geometric.CoefficientCase.Enlargement
