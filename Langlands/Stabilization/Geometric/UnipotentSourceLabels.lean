import Langlands.Stabilization.Geometric.StableLeviAlignment
import Langlands.Stabilization.Geometric.UnipotentGoodPlace

/-! # The stable source label of each enlarged coefficient

Use the actual auxiliary case for a proper term and the enlarged case
itself for a distinguished term. Admissibility of the latter follows
from nonvanishing in the part and the admissible trace inputs.
-/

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

abbrev atLevel : CoefficientCase.{u,v,w,r} F :=
  ⟨A.G, A.Z, A.ζ, S, Y.T, Y.D, Y.C⟩

theorem admissibleParts (h : Y.HasHeckeTrace) : Y.C.AdmissibleParts := by
  obtain ⟨H, he, ⟨T⟩⟩ := h
  change H.toCase = Y.atLevel at he
  change Y.atLevel.C.AdmissibleParts
  rw [← he]
  exact T.descent.parts

theorem admissible_residual (h : Y.HasHeckeTrace)
    (j : ↥(Y.C.residualCoordinates .elliptic q).support) : Y.D.admissibleΔE ⟨q, j.val⟩ := by
  rcases Y.admissibleParts h q with ha | hz
  · exact ha.2 _
  · have hn := Finsupp.mem_support_iff.mp j.property
    exact (hn (DFunLike.congr_fun (Y.C.zero_part hz).2 j.val)).elim

/-- The source of a stable product occurrence in an enlarged group. -/
def sourceLabel (L : Y.atLevel.LowerFamilies) (h : Y.HasHeckeTrace)
    (x : Y.ProductSummand q) (hx : Y.StableSource x) : StableLeviLabel.{u,v,w,r} F S := by
  rcases x with ⟨a | j, _⟩
  · let e := a.val.val.1.1
    let d := a.val.val.1.2
    exact ⟨Y.atLevel.auxiliary e (L.C e), rfl, (Y.C.proper.aux e).quasiSplit, d,
      (L.uses e d).1.mp hx.1, hx.2⟩
  · exact ⟨Y.atLevel, rfl, hx.1, ⟨⟨q, j.val⟩, hx.2.1.2⟩, hx.2.1, Y.admissible_residual h j⟩

theorem sourceLabel_coeff (L : Y.atLevel.LowerFamilies) (h : Y.HasHeckeTrace)
    (x : Y.ProductSummand q) (hx : Y.StableSource x) :
    Y.C.summandCoeff x.val = (Y.sourceLabel L h x hx).coeff := by
  rcases x with ⟨a | j, _⟩
  · exact (L.uses a.val.val.1.1 a.val.val.1.2).2.2.trans (ite_eq_left hx.2)
  · rfl

end Enlargement

namespace StableLevel

variable (R : StableLevel A p S)

/-- Presentations of the enlarged coefficient inputs, before any orbit choice. -/
structure Sources where
  full : R.X.full.atLevel.LowerFamilies
  sub : ∀ i, (R.X.sub i).atLevel.LowerFamilies
  traces : R.X.full.HasHeckeTrace ∧ ∀ i, (R.X.sub i).HasHeckeTrace

variable {R} (L : R.Sources) (h : ∀ x, R.Q.StableSource x)

def Sources.label : R.Q.Term → StableLeviLabel.{u,v,w,r} F S
  | .inl x => R.X.full.sourceLabel L.full L.traces.1 x (h (.inl x))
  | .inr ⟨i,x⟩ => (R.X.sub i).sourceLabel (L.sub i) (L.traces.2 i) x (h (.inr ⟨i,x⟩))

theorem Sources.coeff (x : R.Q.Term) : R.Q.coeff x = (L.label h x).coeff := by
  rcases x with x | ⟨i,x⟩
  · exact R.X.full.sourceLabel_coeff L.full L.traces.1 x (h (.inl x))
  · exact (R.X.sub i).sourceLabel_coeff (L.sub i) (L.traces.2 i) x (h (.inr ⟨i,x⟩))

end StableLevel

namespace IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}

/-- Choices of source presentations for both sides of the flag expansion. -/
structure Sources (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S) where
  base : R.Sources
  aux : ∀ e, (K e).Sources

namespace Sources

variable (L : H.Sources R K) (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x)

def flagLabel : H.Flag R K → StableLeviLabel.{u,v,w,r} F S
  | .inl ⟨e, x⟩ => (L.aux e).label (hk e) x.val
  | .inr x => L.base.label h x.val.val

theorem flagCoeff (y : H.Flag R K) : H.flagCoeff R K y = (L.flagLabel h hk y).coeff := by
  rcases y with ⟨e,x⟩ | x
  · exact (L.aux e).coeff (hk e) x.val
  · exact L.base.coeff h x.val.val

variable (P : FlagOrbits R.Q.Term (H.Flag R K)) (M : StableLeviLabel.Changes.{u,v,w,r} F S)

/-- All occurrences are related to the product representative by changes of
presentation of their source data. -/
def Aligned : Prop :=
  (∀ x b, P.orbit x = some b → M.rel (L.base.label h x) (L.base.label h (P.rep b))) ∧
  ∀ y z, P.flag y = some z → M.rel (L.flagLabel h hk y) (L.base.label h (P.rep z.1))

theorem Aligned.coefficients (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (ha : L.Aligned h hk P M) :
    (∀ x b, P.orbit x = some b → R.Q.coeff x = (L.base.label h (P.rep b)).coeff) ∧
    ∀ y z, P.flag y = some z → H.flagCoeff R K y = (L.base.label h (P.rep z.1)).coeff :=
  ⟨fun x b hx => (L.base.coeff h x).trans (M.coeff_eq hrec (ha.1 x b hx)),
    fun y z hy => (L.flagCoeff h hk y).trans (M.coeff_eq hrec (ha.2 y z hy))⟩

end Sources
end IdentityAuxiliaries
end Langlands.Stabilization.Geometric.CoefficientCase
