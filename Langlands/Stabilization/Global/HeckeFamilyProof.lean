import Langlands.Stabilization.Global.HeckeFamily

/-! # Comparison on full families by stability of class distributions -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum

private theorem onLevel (hl : HeckeLevelsStatement) {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} (f : X.D.space) :
    ∃ S, X.V ⊆ S ∧ ∃ g : X.Level S, includeLevel g = f := by
  obtain ⟨b, hb⟩ := f.property.2.2.2
  obtain ⟨S, hS, hv⟩ := (hl X.D X.U.K X.levels).2.1 b X.V
  exact ⟨S, hS, ⟨f.val, (hv S le_rfl).2 f.val f.property hb⟩, rfl⟩

theorem heckeFamily : HeckeFamilyStatement := by
  intro hl hproj F _ _ X E W _ _ L a B datum ell σ hadm hsym
  let J := B.family datum ell σ
  have ht : J.HasTransfers := by
    rintro e _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := hsym f e
    exact ⟨g, hg.symm⟩
  have hfin : J.FiniteImages := by
    intro f
    obtain ⟨S, hS, g, rfl⟩ := onLevel (X := X) hl f
    refine (B.active S).finite_toSet.subset ?_
    intro e he
    exact by_contra fun ho => he (hadm.inactive S hS g e ho)
  obtain ⟨hsrc, hcoord⟩ := hproj J ht hfin
  refine ⟨ht, hfin, hsrc, ?_, ?_⟩
  · intro e h
    exact ⟨(hcoord e).1.mpr h, fun T b c hm => ((hcoord e).2 T b c hm).mpr h⟩
  intro Q q A A' hstable hid f Y hmatch
  obtain ⟨S, hS, g, rfl⟩ := onLevel (X := X) hl f
  let Z := B.representatives datum ell σ Y
  have hm : ∀ e, (B.M e).Matches (includeLevel g) (Z e) := hmatch
  rw [hid S hS g Z (fun e _ => hm e)]
  let I := B.active S ∪ B.support datum ell σ Y
  let summand := fun e => B.iota e • (B.M e).classTerm q (A' e (Z e))
  have hzero : ∀ e, A' e (Z e) = 0 → summand e = 0 := by
    intro e he
    simp [summand, he, HeckeMatching.classTerm]
  trans ∑ e ∈ I, summand e
  · refine Finset.sum_subset (show B.active S ⊆ I from Finset.subset_union_left) ?_
    intro e _ ho
    have hst : (B.Y e).stable (Z e) = (B.Y e).stable 0 := by
      rw [map_zero, ← show (B.M e).orbital (includeLevel g) = (B.Y e).stable (Z e) from hm e]
      exact hadm.inactive S hS g e ho
    exact hzero e ((hstable e _ _ hst).trans (map_zero _))
  · symm
    refine Finset.sum_subset (show B.support datum ell σ Y ⊆ I from Finset.subset_union_right) ?_
    intro e _ ho
    have hY : Y.val e = 0 := by_contra fun hn => ho (Y.property.1.mem_toFinset.mpr hn)
    have hZ : Z e = 0 := Subtype.ext (congrArg (fun x : J.Test e => x.val) hY)
    apply hzero
    rw [hZ, map_zero]

end Langlands.Stabilization.Global
