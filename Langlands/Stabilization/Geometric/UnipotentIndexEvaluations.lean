import Langlands.Stabilization.Geometric.UnipotentColumnTransport
import Langlands.Stabilization.Geometric.UnipotentConstantTerms

/-! Evaluate the columns on all potential sources, independently of the coefficients. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {p : A.ζ.Part A.V}

/-- Residual indices have stable first factor even when their coefficient vanishes. -/
theorem Enlargement.indexFactors_stable (Y : A.Enlargement S) {a : A.ζ.Part S}
    (ht : Y.StableTensor) (x : Y.SourceIndex a) (hx : x.isRight) :
    (Y.indexFactors x).1 ∈ A.D.Δ := by
  have hs : Y.I.productE (Y.indexFactors x).1 (Y.indexFactors x).2 ∈ Y.D.Δ := by
    cases x with
    | inl x => cases hx
    | inr j =>
      rw [show Y.I.productE (Y.indexFactors (.inr j)).1 (Y.indexFactors (.inr j)).2 =
        ⟨a,j.val⟩ from j.property.2.2.2.choose_spec]
      exact j.property.2.1.1.2
  intro f hf
  obtain ⟨g,hg⟩ := ht.2 (Y.indexFactors x).2
  have h : Y.D.endoscopic (Y.I.productE (Y.indexFactors x).1 (Y.indexFactors x).2)
      (Y.P.tensor f g) = 0 := hs (ht.1 f hf g)
  rw [Y.I.productE_apply] at h
  exact (mul_eq_zero.mp h).resolve_right hg

namespace StableLevel

variable (R : StableLevel A p S)

/-- Original-place distribution represented by a restriction column. -/
def indexVector : R.SourceIndex → A.D.U p
  | .inl a => A.transferImage (A.projectΓ p) (R.X.full.indexFactors a).1
  | .inr ⟨i,a⟩ => (R.L.levi i).indΔ ((R.X.sub i).indexFactors a).1 p

theorem repr_indexVector (a : R.SourceIndex) :
    (A.D.B p).repr (R.indexVector a) = R.column a := by
  rcases a with a | ⟨i,a⟩
  · exact fullColumn_eq (A := A) p _
  · rfl

theorem indexVector_stable (ht : R.StabilityInputs) (a : R.ResidualIndex) :
    A.D.stablyNull ≤ LinearMap.ker (R.indexVector a.val).val := by
  rcases a with ⟨a | ⟨i,a⟩,ha⟩
  · exact project_stable _ (R.X.full.indexFactors_stable ht.1 a ha)
  · exact (R.L.levi i).indΔ_stable (ht.2 i).2 (R.Q.induction i) _
      ((R.X.sub i).indexFactors_stable (ht.2 i).1 a ha)

variable {R} {f : A.T.space} (T : R.ConstantTerms f)

/-- Restrict to the original identity part before evaluating the old test
or its Levi constant term. -/
def ConstantTerms.indexFactor : R.SourceIndex → OriginalFactor F
  | .inl a =>
    let d := (R.X.full.indexFactors a).1
    ⟨A.setting,f,if d.1 = p then some d else none⟩
  | .inr ⟨i,a⟩ =>
    let d := ((R.X.sub i).indexFactors a).1
    let M := (R.L.levi i).M
    ⟨M.setting,T.test i,if M.ζ.IsUnipotentPart M.V d.1 then some d else none⟩

theorem ConstantTerms.index_eval (hs : ∀ i, (R.L.levi i).SupportedAt p) (a : R.SourceIndex) :
    (R.indexVector a).val f = (T.indexFactor a).eval := by
  rcases a with a | ⟨i,a⟩
  · simp only [indexVector,indexFactor]
    generalize (R.X.full.indexFactors a).1 = d
    rcases d with ⟨q,j⟩
    by_cases h : q = p
    · subst q
      rw [A.transferImage_projectΓ,ite_eq_left rfl]
      rfl
    · rw [A.transferImage_projectΓ_of_ne p q h,ite_eq_right h]
      rfl
  · refine ((R.L.levi i).indΔ_eval (hs i) (R.Q.induction i) (T.law i)
      ((R.X.sub i).indexFactors a).1).trans ?_
    simp only [indexFactor]
    split_ifs <;> rfl

end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

/-- Push the auxiliary residual vector to the original group, retaining
every contribution in each transfer fibre. -/
def flagVector : H.FlagIndex R K → A.D.U p
  | .inl ⟨e,a⟩ => (A.C.proper.aux e).project p (H.q e) ((K e).indexVector a.val)
  | .inr a => R.indexVector a.val.val

theorem repr_flagVector (a : H.FlagIndex R K) (j : A.D.delta p) :
    (A.D.B p).repr (H.flagVector R K a) j = H.flagColumn R K a j := by
  rcases a with ⟨e,a⟩ | a
  · refine ((A.C.proper.aux e).project_entry p (q := H.q e) ((K e).indexVector a.val) j).trans ?_
    exact congrArg (fun c => (A.C.proper.aux e).pushColumn p (q := H.q e) c j)
      ((K e).repr_indexVector a.val)
  · exact DFunLike.congr_fun (R.repr_indexVector a.val.val) j

variable {H R K} {f : A.T.space} (T : H.Matched R K f)

def Matched.indexFactor : H.FlagIndex R K → OriginalFactor F
  | .inl ⟨e,a⟩ => (T.aux e).indexFactor a.val
  | .inr a => T.base.indexFactor a.val.val

theorem Matched.index_eval (L : H.TestLaws R K) (a : H.FlagIndex R K) :
    (H.flagVector R K a).val f = (T.indexFactor a).eval := by
  rcases a with ⟨e,a⟩ | a
  · exact ((A.C.proper.aux e).project_eval (L.matching e).2 (L.span e) (L.forward e)
      (T.law e) _ ((K e).indexVector_stable (L.stable e) a)).trans
      ((T.aux e).index_eval (fun i => ((L.stable e).2 i).2.2) a.val)
  · exact T.base.index_eval L.supported a.val.val

end IdentityAuxiliaries
end Langlands.Stabilization.Geometric.CoefficientCase
