import Langlands.Stabilization.Global.DihedralSeparation

/-! # From ordinary test actions to separation of whole tuples -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
universe k z

namespace Dihedral.PacketTest

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

private theorem trace_smul (v : R.places) (a : R.label v) (c : ℂ)
    (p : X.D.localTests R.σ v.val) : R.localTrace v a (c • p) = c * R.localTrace v a p := by
  let T := R.rep v a
  let := (R.volume v).measurable
  have h : T.act (c • p) = c • T.act p := by
    ext x
    rw [smul_apply, T.integrated, T.integrated, ← integral_smul]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_assoc]
  change operatorTrace (T.act (c • p)) = c * operatorTrace (T.act p)
  rw [h, operatorTrace_smul _ _ (T.traceClass p)]

private theorem tuples (e : R.Labels) : R.Separates ↔ ∀ a : R.Labels,
    ∃ h : R.Tests, ∀ b, R.productTrace b h = if b = a then 1 else 0 := by
  constructor
  · intro hs a
    choose h hh using fun v => hs v (a v)
    refine ⟨h, fun b => ?_⟩
    unfold productTrace
    split_ifs with he
    · subst b
      exact Finset.prod_eq_one (fun v _ => (hh v (a v)).trans (ite_eq_left rfl))
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ v) ((hh v (b v)).trans (ite_eq_right hv))
  · intro hs v a
    obtain ⟨h, hh⟩ := hs (Function.update e v a)
    let c := ∏ w ∈ Finset.univ.erase v, R.localTrace w (e w) (h w)
    refine ⟨c • h v, fun b => ?_⟩
    have hinj : Function.update e v b = Function.update e v a ↔ b = a := by
      constructor
      · intro he
        simpa using congrFun he v
      · rintro rfl
        rfl
    rw [R.trace_smul]
    refine Eq.trans ?_ ((hh (Function.update e v b)).trans (by simp only [hinj]))
    unfold productTrace
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), Function.update_self]
    refine congrArg (fun z => z * R.localTrace v b (h v)) (Finset.prod_congr rfl ?_)
    intro w hw
    rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]

end Dihedral.PacketTest

theorem dihedralSeparation : DihedralSeparationStatement.{k,z} := by
  intro hsep hglobal hlocal hcorr hprod hinterp F _ _ X S f R red hz ht hσ hu
  let : Smooth X.G.X.hom := red.smooth
  have hs := hsep X.D R.σ red hz ht (fun v x => (hσ v _).trans (hσ v x))
  have hc : ∀ v, TestAction.ClosedUnderProducts (R.rep v) := by
    intro v p g
    obtain ⟨q, _, hq⟩ := hprod hcorr R.product red hz ht hσ v (R.volume v) p g
    exact ⟨q, fun a => hq (R.rep v a) (hu v a)⟩
  have he : R.Separates ↔ ∀ v,
      Pairwise (fun a b => ¬ (R.rep v a).hilbert.IsEquivalent (R.rep v b).hilbert) := by
    rw [hinterp R hu hc]
    exact ⟨fun h v => (h v).1, fun h v => ⟨h v, fun a =>
      hlocal hglobal R.product v.val (R.rep v a) hz hs (R.irreducible v a).1⟩⟩
  exact ⟨he, fun ⟨e⟩ => he.symm.trans (R.tuples e)⟩

end Langlands.Stabilization.Global
