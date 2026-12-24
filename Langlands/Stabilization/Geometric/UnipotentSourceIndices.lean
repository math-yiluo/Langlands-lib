import Langlands.Stabilization.Geometric.UnipotentSystemFlags

/-! # Enlarged source indices before restriction to nonzero coefficients -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

namespace Enlargement

variable (Y : A.Enlargement S) {q : A.ζ.Part S}

/-- The target of a proper transfer, or a residual coordinate, factors
at the original and added places. -/
def Factors (q : A.ζ.Part S) (j : Y.D.delta q) : Prop :=
  ∃ d : A.D.ΔE × Y.I.Stable, Y.I.productE d.1 d.2 = ⟨q,j⟩

/-- Potential sources retain the auxiliary pair even when two pairs have
the same image. No condition on the size of a coefficient is imposed. -/
abbrev SourceIndex (q : A.ζ.Part S) :=
  {a : Y.C.proper.Fibre q // a.val.1 ∈ Y.C.lowerEll ∧
    (Y.C.proper.aux a.val.1.1).basis.admissibleΔE a.val.1.2.val ∧ Y.Factors q a.val.2} ⊕
  {j : Y.D.delta q // A.G.toMultipleGroup.IsQuasiSplit ∧ (⟨q,j⟩ : Y.D.ΔE) ∈ Y.C.Δunip ∧
    Y.D.admissibleΔE ⟨q,j⟩ ∧ Y.Factors q j}

variable (L : Y.atLevel.LowerFamilies)

def indexLabel : Y.SourceIndex q → StableLeviLabel.{u,v,w,r} F S
  | .inl a =>
    let e := a.val.val.1.1
    let d := a.val.val.1.2
    ⟨Y.atLevel.auxiliary e (L.C e), rfl, (Y.C.proper.aux e).quasiSplit, d,
      (L.uses e d).1.mp a.property.1, a.property.2.1⟩
  | .inr j =>
    ⟨Y.atLevel, rfl, j.property.1, ⟨⟨q,j.val⟩,j.property.2.1.1.2⟩,
      j.property.2.1.1, j.property.2.2.1⟩

/-- Only nonvanishing of the stable coefficient is needed to put the
index in the finite support of the product sum. -/
def realizeIndex (a : Y.SourceIndex q) (hn : (Y.indexLabel L a).coeff ≠ 0) :
    Y.ProductSummand q := by
  cases a with
  | inl a =>
    refine ⟨.inl ⟨a.val, Finsupp.mem_support_iff.mpr ?_⟩, a.property.2.2⟩
    change Y.atLevel.C.lower .elliptic ⟨a.val.val.1.1, a.val.val.1.2⟩ ≠ 0
    rw [(L.uses _ _).2.2, ite_eq_left a.property.2.1]
    exact hn
  | inr j =>
    exact ⟨.inr ⟨j.val, Finsupp.mem_support_iff.mpr hn⟩, j.property.2.2.2⟩

theorem realizeIndex_stable (a : Y.SourceIndex q) (hn) :
    Y.StableSource (Y.realizeIndex L a hn) := by
  cases a with
  | inl a => exact ⟨a.property.1, a.property.2.1⟩
  | inr j => exact ⟨j.property.1, j.property.2.1⟩

def readIndex (h : Y.HasHeckeTrace) (x : Y.ProductSummand q) (hx : Y.StableSource x) :
    Y.SourceIndex q := by
  rcases x with ⟨a | j, hp⟩
  · exact .inl ⟨a.val, hx.1, hx.2, hp⟩
  · exact .inr ⟨j.val, hx.1, hx.2, Y.admissible_residual h j, hp⟩

theorem read_realize (h : Y.HasHeckeTrace) (a : Y.SourceIndex q) (hn) :
    Y.readIndex h (Y.realizeIndex L a hn) (Y.realizeIndex_stable L a hn) = a := by
  cases a <;> rfl

theorem label_realize (h : Y.HasHeckeTrace) (a : Y.SourceIndex q) (hn) (hx) :
    Y.sourceLabel L h (Y.realizeIndex L a hn) hx = Y.indexLabel L a := by
  cases a <;> rfl

end Enlargement

namespace StableLevel

variable (R : StableLevel A p S)

abbrev SourceIndex :=
  R.X.full.SourceIndex R.Q.full ⊕ Σ i, (R.X.sub i).SourceIndex (R.Q.sub i)

def IsResidual : R.SourceIndex → Prop
  | .inl x => x.isRight
  | .inr ⟨_,x⟩ => x.isRight

variable {R}

namespace Sources

variable (L : R.Sources)

def indexLabel : R.SourceIndex → StableLeviLabel.{u,v,w,r} F S
  | .inl a => R.X.full.indexLabel L.full a
  | .inr ⟨i,a⟩ => (R.X.sub i).indexLabel (L.sub i) a

def realize (a : R.SourceIndex) (hn : (L.indexLabel a).coeff ≠ 0) : R.Q.Term := by
  rcases a with a | ⟨i,a⟩
  · exact .inl (R.X.full.realizeIndex L.full a hn)
  · exact .inr ⟨i,(R.X.sub i).realizeIndex (L.sub i) a hn⟩

theorem stable (a : R.SourceIndex) (hn) : R.Q.StableSource (L.realize a hn) := by
  rcases a with a | ⟨i,a⟩
  · exact R.X.full.realizeIndex_stable L.full a hn
  · exact (R.X.sub i).realizeIndex_stable (L.sub i) a hn

theorem distinguished (a : R.SourceIndex) (hn) :
    R.Q.Distinguished (L.realize a hn) ↔ R.IsResidual a := by
  rcases a with (a | j) | ⟨i,a | j⟩ <;> rfl

def readIndex (x : R.Q.Term) (hx : R.Q.StableSource x) : R.SourceIndex := by
  rcases x with x | ⟨i,x⟩
  · exact .inl (R.X.full.readIndex L.traces.1 x hx)
  · exact .inr ⟨i,(R.X.sub i).readIndex (L.traces.2 i) x hx⟩

theorem read_realize (a : R.SourceIndex) (hn) :
    L.readIndex (L.realize a hn) (L.stable a hn) = a := by
  rcases a with a | ⟨i,a⟩
  · exact congrArg Sum.inl (R.X.full.read_realize L.full L.traces.1 a hn)
  · exact congrArg (fun t => (Sum.inr ⟨i,t⟩ : R.SourceIndex))
      ((R.X.sub i).read_realize (L.sub i) (L.traces.2 i) a hn)

theorem label_realize (h : ∀ x, R.Q.StableSource x) (a : R.SourceIndex) (hn) :
    L.label h (L.realize a hn) = L.indexLabel a := by
  rcases a with a | ⟨i,a⟩
  · exact R.X.full.label_realize L.full L.traces.1 a hn _
  · exact (R.X.sub i).label_realize (L.sub i) (L.traces.2 i) a hn _

theorem realize_injective {a b : R.SourceIndex} {ha hb}
    (he : L.realize a ha = L.realize b hb) : a = b := by
  let l : {x // R.Q.StableSource x} → R.SourceIndex := fun x => L.readIndex x.val x.property
  have hh : (⟨L.realize a ha,L.stable a ha⟩ : {x // R.Q.StableSource x}) =
      ⟨L.realize b hb,L.stable b hb⟩ := Subtype.ext he
  exact (L.read_realize a ha).symm.trans ((congrArg l hh).trans (L.read_realize b hb))

theorem label_read (h : ∀ x, R.Q.StableSource x) (x : R.Q.Term) :
    L.indexLabel (L.readIndex x (h x)) = L.label h x := by
  rcases x with ⟨a | j,_⟩ | ⟨i,⟨a | j,_⟩⟩ <;> rfl

theorem read_nonzero (h : ∀ x, R.Q.StableSource x) (x : R.Q.Term) :
    (L.indexLabel (L.readIndex x (h x))).coeff ≠ 0 := by
  rw [L.label_read, ← L.coeff h]
  rcases x with x | ⟨i,x⟩
  · exact R.X.full.C.summandCoeff_ne_zero x.val
  · exact (R.X.sub i).C.summandCoeff_ne_zero x.val

theorem realize_read (h : ∀ x, R.Q.StableSource x) (x : R.Q.Term) :
    L.realize (L.readIndex x (h x)) (L.read_nonzero h x) = x := by
  rcases x with ⟨a | j,_⟩ | ⟨i,⟨a | j,_⟩⟩ <;> rfl

/-- When all occurrences have stable sources, support on the enlarged
stable labels describes the whole product sum. -/
def equiv (h : ∀ x, R.Q.StableSource x) :
    {a : R.SourceIndex // (L.indexLabel a).coeff ≠ 0} ≃ R.Q.Term where
  toFun a := L.realize a.val a.property
  invFun x := ⟨L.readIndex x (h x), L.read_nonzero h x⟩
  left_inv a := Subtype.ext (L.read_realize a.val a.property)
  right_inv := L.realize_read h

end Sources
end StableLevel
end Langlands.Stabilization.Geometric.CoefficientCase
