import Langlands.Stabilization.Geometric.UnipotentIndexEvaluations
import Langlands.Stabilization.Geometric.UnipotentPositionFibres

/-! # Normalized tensor tests for unrestricted unipotent indices -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}

namespace StableLeviLabel

abbrev Tests (d : StableLeviLabel.{0,0,0,0} F S) := d.B.T.space

def evaluate (d : StableLeviLabel.{0,0,0,0} F S) (g : d.Tests) : ℂ := d.B.D.endoscopic d.δ.val g

end StableLeviLabel

namespace CoefficientCase
namespace Enlargement

variable (Y : A.Enlargement S) (L : Y.atLevel.LowerFamilies) {q : A.ζ.Part S}

/-- Use a test normalized on this one extended added-place index. For a
proper pair transfer the resulting tensor to its actual auxiliary group. -/
def Lift : ∀ a : Y.SourceIndex q, A.T.space → (Y.indexLabel L a).Tests → Prop
  | .inl x, f, g => ∃ u, Y.I.stableOrbital (Y.indexFactors (.inl x)).2 u = 1 ∧
      (Y.C.proper.aux x.val.val.1.1).Match (Y.P.tensor f u) g
  | .inr j, f, g => ∃ u, Y.I.stableOrbital (Y.indexFactors (.inr j)).2 u = 1 ∧
      Y.P.tensor f u = g

theorem exists_lift (a : Y.SourceIndex q) (f : A.T.space) (h : Y.Coverage)
    (hm : ¬ a.isRight → Y.C.proper.Matches) : ∃ g, Y.Lift L a f g := by
  obtain ⟨u,hu⟩ := h.products.stable_ne_zero h.independent (Y.indexFactors a).1 (Y.indexFactors a).2
  let t := (Y.I.stableOrbital (Y.indexFactors a).2 u)⁻¹ • u
  have ht : Y.I.stableOrbital (Y.indexFactors a).2 t = 1 := by simp [t,hu]
  cases a with
  | inl x =>
    obtain ⟨g,hg⟩ := (hm (by simp) x.val.val.1.1).1.1 (Y.P.tensor f t)
    exact ⟨g,t,ht,hg⟩
  | inr j => exact ⟨_,t,ht,rfl⟩

theorem lift_eval (a : Y.SourceIndex q) (f : A.T.space) (g : (Y.indexLabel L a).Tests)
    (h : Y.Lift L a f g) (hm : ¬ a.isRight → Y.C.proper.Matches) :
    (Y.indexLabel L a).evaluate g = A.D.endoscopic (Y.indexFactors a).1 f := by
  cases a with
  | inl x =>
    obtain ⟨u,hu,hg⟩ := h
    let E := Y.C.proper.aux x.val.val.1.1
    let d := x.val.val.1.2
    change E.basis.endoscopic d.val g = _
    have he : E.image d = some (Y.I.productE (Y.indexFactors (.inl x)).1
        (Y.indexFactors (.inl x)).2) :=
      x.val.property.trans (congrArg some x.property.2.2.choose_spec.symm)
    have hv := (hm (by simp) x.val.val.1.1).2 _ _ hg d
    rw [he] at hv
    refine hv.trans ?_
    exact (Y.I.productE_apply _ _ _ _).trans (by rw [hu,mul_one])
  | inr j =>
    obtain ⟨u,hu,rfl⟩ := h
    change Y.D.endoscopic ⟨q,j.val⟩ (Y.P.tensor f u) = _
    have he : Y.I.productE (Y.indexFactors (.inr j)).1 (Y.indexFactors (.inr j)).2 =
        ⟨q,j.val⟩ := j.property.2.2.2.choose_spec
    rw [← he,Y.I.productE_apply,hu,mul_one]

theorem lift_factor (a : Y.SourceIndex q) (f : A.T.space) (r : Prop) [Decidable r]
    (g : (Y.indexLabel L a).Tests) (h : Y.Lift L a (if r then f else 0) g)
    (hm : ¬ a.isRight → Y.C.proper.Matches) : (Y.indexLabel L a).evaluate g =
      OriginalFactor.eval ⟨A.setting,f,if r then some (Y.indexFactors a).1 else none⟩ := by
  rw [Y.lift_eval L a _ g h hm]
  by_cases hr : r
  · rw [ite_eq_left hr,ite_eq_left hr]; rfl
  · rw [ite_eq_right hr,ite_eq_right hr,map_zero]; rfl

end Enlargement

namespace StableLevel

variable {R : StableLevel A p S} {f : A.T.space} (T : R.ConstantTerms f) (L : R.Sources)

/-- Apply the identity projection on the original test before tensoring. -/
def ConstantTerms.Lift : ∀ a, (L.indexLabel a).Tests → Prop
  | .inl x, g => R.X.full.Lift L.full x
      (if (R.X.full.indexFactors x).1.1 = p then f else 0) g
  | .inr ⟨i,x⟩, g => (R.X.sub i).Lift (L.sub i) x
      (if (R.L.levi i).M.ζ.IsUnipotentPart (R.L.levi i).M.V ((R.X.sub i).indexFactors x).1.1
        then T.test i else 0) g

def AllMatching (R : StableLevel A p S) : Prop :=
  R.X.full.C.proper.Matches ∧ ∀ i, (R.X.sub i).C.proper.Matches

def AllCoverage (R : StableLevel A p S) : Prop :=
  R.X.full.Coverage ∧ ∀ i, (R.X.sub i).Coverage

theorem ConstantTerms.exists_lift (a : R.SourceIndex) (hc : R.AllCoverage)
    (hm : ¬ R.IsResidual a → R.AllMatching) : ∃ g, T.Lift L a g := by
  rcases a with x | ⟨i,x⟩
  · exact R.X.full.exists_lift L.full x _ hc.1 (fun hn => (hm hn).1)
  · exact (R.X.sub i).exists_lift (L.sub i) x _ (hc.2 i) (fun hn => (hm hn).2 i)

theorem ConstantTerms.lift_eval (a : R.SourceIndex) (g : (L.indexLabel a).Tests)
    (h : T.Lift L a g) (hm : ¬ R.IsResidual a → R.AllMatching) :
    (L.indexLabel a).evaluate g = (T.indexFactor a).eval := by
  rcases a with x | ⟨i,x⟩
  · exact R.X.full.lift_factor L.full x f ((R.X.full.indexFactors x).1.1 = p) g h
      (fun hn => (hm hn).1)
  · exact (R.X.sub i).lift_factor (L.sub i) x (T.test i)
      ((R.L.levi i).M.ζ.IsUnipotentPart (R.L.levi i).M.V ((R.X.sub i).indexFactors x).1.1)
      g h (fun hn => (hm hn).2 i)

end StableLevel

namespace IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {f : A.T.space}
    (T : H.Matched R K f) (L : H.Sources R K)

def Matched.Lift : ∀ a, (L.indexLabel a).Tests → Prop
  | .inl ⟨e,a⟩, g => (T.aux e).Lift (L.aux e) a.val g
  | .inr a, g => T.base.Lift L.base a.val.val g

theorem Matched.exists_lift (a : H.FlagIndex R K) (hc : R.AllCoverage)
    (hk : ∀ e, (K e).AllCoverage) : ∃ g, T.Lift L a g := by
  rcases a with ⟨e,a⟩ | a
  · exact (T.aux e).exists_lift (L.aux e) a.val (hk e) fun hn => (hn a.property).elim
  · exact T.base.exists_lift L.base a.val.val hc fun hn => (hn a.val.property).elim

theorem Matched.lift_eval (a : H.FlagIndex R K) (g : (L.indexLabel a).Tests)
    (h : T.Lift L a g) : (L.indexLabel a).evaluate g = (T.indexFactor a).eval := by
  rcases a with ⟨e,a⟩ | a
  · exact (T.aux e).lift_eval (L.aux e) a.val g h fun hn => (hn a.property).elim
  · exact T.base.lift_eval L.base a.val.val g h fun hn => (hn a.val.property).elim

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
