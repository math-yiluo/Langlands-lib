import Langlands.Endoscopy.Weighted.TorusLieMeasure
import Langlands.Endoscopy.Weighted.ReductionHaarProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Existence and normalization of torus-induced measures -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

open QuotientIntegration

universe u v w i j k

private theorem measures_ext {F : Type*} [Field F] {D : LieSumData F}
    {m n : D.Measures} (h : ∀ c, m.dt c = n.dt c) : m = n := by
  have hdt := funext h
  have hq : m.ν = n.ν := by
    funext c
    simpa only [inv_one, one_smul] using D.quotient_scale n m one_pos
      (fun j => (h j).trans (one_smul ℝ≥0 _).symm) c
  cases m
  cases n
  congr

private theorem map_symm_then_map {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (f : A ≃ₜ* B) (m : Measure B) : (m.map f.symm).map f = m := by
  have hf : Measurable f := f.continuous.measurable
  have hg : Measurable f.symm := f.symm.continuous.measurable
  rw [Measure.map_map hf hg]
  simp only [Function.comp_def, ContinuousMulEquiv.apply_symm_apply, Measure.map_id']

theorem torusLieMeasure {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LieSumData.{u,v,w,i,j,k} F) [T2Space D.G]
    [D.dg.Regular] [D.dg.IsMulRightInvariant]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) (f : D.TorusIdentifications T) : TorusLieMeasureStatement D e hT f := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  let : LocallyCompactSpace (rationalPoints T.toGrp) := rationalPoint_locallyCompactSpace F T.toGrp
  let : SecondCountableTopology (rationalPoints T.toGrp) :=
    rationalPoint_secondCountableTopology F T.toGrp
  let : IsCommMonObj T.toGrp.X := T.comm
  refine ⟨?_, ?_, ?_⟩
  · intro dt hdt
    let dc := fun c => dt.map (f c)
    let hi : ∀ c, (dc c).IsHaarMeasure := fun c => (f c).isHaarMeasure_map dt
    let hr : ∀ c, (dc c).IsMulRightInvariant := fun c => isMulRightInvariant_map (f c) dt
    have hc (c : D.C) : CompatibleMeasureExists (stabilizer D.G (D.point c)) D.dg (dc c) := by
      have : (dc c).Regular := Measure.Regular.map (f c).toHomeomorph
      exact compatibleMeasureExists _ (D.closed c) D.dg (dc c)
    let m : D.Measures := {
      dt := dc
      haar := hi
      right := hr
      ν := fun c => (hc c).choose
      compatible := fun c => (hc c).choose_spec }
    exact ⟨m, fun _ => rfl, fun n hn => measures_ext hn⟩
  · intro dt hdt m
    have ho := (torusPositive_properties T hT).1
    have hf (c : D.C) : Measurable (f c).symm := (f c).symm.continuous.measurable
    constructor
    · intro hm c
      have heq : (m.dt c).map (f c).symm = dt := by
        rw [hm c]
        exact map_symm_then_map (f c).symm dt
      rw [← Measure.map_apply (hf c) ho.measurableSet, heq, hdt.2]
    · intro h c
      have hc : ReductionHaar e hT ((m.dt c).map (f c).symm) := by
        refine ⟨(f c).symm.isHaarMeasure_map (m.dt c), ?_⟩
        rw [Measure.map_apply (hf c) ho.measurableSet]
        exact h c
      rw [← (reductionHaar e hT).2.1.unique hc hdt, map_symm_then_map]
  · intro a ha dt m n hm hn
    have hs (c : D.C) : n.dt c = a • m.dt c := by
      rw [hm c, hn c, Measure.map_smul]
      exact (f c).continuous.measurable.aemeasurable
    exact ⟨hs, D.quotient_scale m n ha hs⟩

end Langlands.Endoscopy.Weighted
