import Langlands.Endoscopy.Weighted.FacetSeparatingSteps
import Langlands.Endoscopy.Weighted.FacetGradeKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetGradeKernelVolumeReduction
import Langlands.Endoscopy.Weighted.FacetLeviMassIndex
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof

/-! # From relative indices to grade-kernel masses -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

private theorem add_real_eq_relIndex_div_mul {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [hm : m.IsAddLeftInvariant] (B K : AddSubgroup V)
    (hBo : IsOpen (B : Set V)) (hBc : IsCompact (B : Set V))
    (hKo : IsOpen (K : Set V)) (hKc : IsCompact (K : Set V)) :
    m.real K = (B.relIndex K : ℝ) / K.relIndex B * m.real B := by
  let : MeasurableSpace (Multiplicative V) := ‹MeasurableSpace V›
  have : BorelSpace (Multiplicative V) := ‹BorelSpace V›
  let m' : Measure (Multiplicative V) := m
  have : m'.IsMulLeftInvariant := ⟨hm.map_add_left_eq_self⟩
  exact real_eq_relIndex_div_mul m' B.toSubgroup K.toSubgroup hBo hBc hKo hKc

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {b : Words W} {N : ℕ} {t : Transport R k} {v w : ToralPoint D ℚ}
  {e : ℕ} {f : C.Coordinates}

/-- At nearby positions the grade kernel at `w` fixes `v`. The weak lattice
at each depth of `v` is detected by the reduction at a depth of `w`. -/
theorem NoCrossing.gradeKernel_le_fixer (hnc : NoCrossing R e v w) (he : 0 < e)
    (hg : f.Gridded e) (hp : WaldspurgerGood N (ringChar k)) (hn : Module.finrank ℤ D.X ≤ N)
    (hb : C.NormalizedBy b) (hr : C.Realizes t) (hv : t.Position v) (hw : t.Position w) :
    f.gradeKernel (fun d => hr.leading_range d hw f) ≤ C.fixer v := by
  rintro g ⟨y, hy, rfl⟩
  have hk : f.gradePerm (fun d => hr.leading_range d hw f) y = 1 := hy
  change C.Fixes v y.val
  refine (FixesRational.fixesRational hp hn hb hr hv y.val).mpr
    ⟨((C.fixes_iff w y.val).mp y.property).1, fun d X => ?_⟩
  rw [f.splitBound_iff, f.splitBound_iff]
  obtain ⟨s, hs⟩ := hnc.symm.exists_cut he d
  obtain ⟨hle, hdet⟩ := hg.detect hs (hr.leading_range s hw f).le
  by_cases hX : X ∈ f.lattice w s
  · let Y : f.lattice w s := ⟨X, hX⟩
    have hred := f.gradePerm_reduce (fun d => hr.leading_range d hw f) y Y
    rw [hk] at hred
    exact (hdet (f.latticeAct y s Y)).trans
      ((iff_of_eq (congrArg (fun z => z ∈ t.allowed v d w s) hred.symm)).trans (hdet Y).symm)
  · refine iff_of_false (fun h => hX ?_) (fun h => hX (hle h))
    simpa only [inv_smul_smul] using f.smul_mem_lattice ((C.fixer w).inv_mem y.property) (hle h)

private theorem gradeKernel_compact (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hb : C.NormalizedBy b) (hr : C.Realizes t)
    (f : C.Coordinates) (hv : t.Position v) :
    IsCompact (f.gradeKernel (fun d => hr.leading_range d hv f) : Set (rationalPoints C.G)) :=
  (fullFixerTopology hp hn hb hr hv).2.of_isClosed_subset
    ((f.gradeKernel _).isClosed_of_isOpen (gradeKernelOpen hp hn hb hr f hv))
    (f.gradeKernel_le _)

private theorem exists_lieHaar (C : Chart R P) :
    ∃ m : Measure (RationalLie.Space C.G), m.IsAddHaarMeasure := by
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  have := IsModuleTopology.toContinuousSMul F (RationalLie.Space C.G)
  have : BorelSpace (RationalLie.Space C.G) := ⟨rfl⟩
  let b := Lie.coordinateEquiv (Lie.finiteCoordinates C.G) F
  let h : RationalLie.Space C.G ≃ₜ (Fin _ → F) :=
    { b.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap }
  have : LocallyCompactSpace (RationalLie.Space C.G) := h.isOpenEmbedding.locallyCompactSpace
  exact ⟨Measure.addHaar, inferInstance⟩

/-- Relative-index comparison along separating directions suffices to compare
masses at arbitrary rational positions. -/
theorem gradeKernelLieMass_of_steps (hd : SeparatingDirectionStatement.{i,x,y,r,u})
    (hs : GradeKernelStepIndexStatement.{i,x,y,r,u}) : GradeKernelLieMassStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C b t v₀ z z' N hp hn hb hr _ G₀ f hz hz'
  obtain ⟨m, hm⟩ := exists_lieHaar C
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  have : BorelSpace (RationalLie.Space C.G) := ⟨rfl⟩
  let M := fun v (hv : t.Position v) => G₀.gradeKernelVolume f hr hv /
    m.real (f.strict v 0 : Set (RationalLie.Space C.G))
  have pos (v : ToralPoint D ℚ) := (strict_measure_real_pos f v m).ne'
  obtain ⟨e, he, -, -, hg, -⟩ := hr.common_grid hr f f
  refine ⟨m, hm, (div_eq_div_iff (pos z) (pos z')).mp ?_⟩
  refine SeparatingSteps.constant hd hp hn hb hr he M ?_ hz hz'
  intro v w hv hw hnc c δ hδ hi hc hu
  have h₁ := hs hp hn hb hr hv hw f e he hg hnc
    (hnc.gradeKernel_le_fixer he hg hp hn hb hr hv hw) c δ hδ hi hc hu
  have h₂ := hs hp hn hb hr hw hv f e he hg hnc.symm
    (hnc.symm.gradeKernel_le_fixer he hg hp hn hb hr hw hv)
    (-c) δ hδ (by simp [hi]) hc.neg (fun j => by
      rw [LinearMap.neg_apply, Int.cast_neg, mul_neg, ← hu j, neg_sub])
  have ht := (latticeTopology f v 0).2.2
  have ht' := (latticeTopology f w 0).2.2
  unfold M Chart.Base.gradeKernelVolume
  rw [div_eq_div_iff (pos v) (pos w),
    real_eq_relIndex_div_mul _ _ _ (gradeKernelOpen hp hn hb hr f hv)
      (gradeKernel_compact hp hn hb hr f hv) (gradeKernelOpen hp hn hb hr f hw)
      (gradeKernel_compact hp hn hb hr f hw),
    add_real_eq_relIndex_div_mul m _ _ ht.1 ht.2.1 ht'.1 ht'.2.1, h₁, h₂]
  ring

end Langlands.Endoscopy.Weighted.Facet
