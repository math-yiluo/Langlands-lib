import Langlands.Endoscopy.Weighted.FacetGradeKernelVolumeInputs
import Langlands.Endoscopy.Weighted.FacetLatticeTopologyProof

/-! # Grade-kernel volumes from Lie lattice masses

This module proves `gradeKernelVolume_of_inputs`: `GradeKernelVolumeStatement`
follows from `LatticeMassProductStatement` and `GradeKernelLieMassStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie ENNReal

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- A subgroup `L` whose quotient by a measurable subgroup `S ≤ L` is identified
with a finite group `Q` (through a surjection `L → Q` with kernel `S`) has
`|Q|` times the mass of `S` for any left-invariant measure. -/
theorem measure_eq_card_mul_of_surjective {V Q : Type*} [AddCommGroup V] [AddCommGroup Q]
    [Finite Q] [MeasurableSpace V] [MeasurableAdd V] (m : Measure V) [m.IsAddLeftInvariant]
    (L S : AddSubgroup V) (hSL : S ≤ L) (hS : MeasurableSet (S : Set V))
    (ρ : L →+ Q) (hρ : Function.Surjective ρ) (hker : ∀ X : L, ρ X = 0 ↔ X.val ∈ S) :
    m (L : Set V) = Nat.card Q * m (S : Set V) := by
  classical
  have := Fintype.ofFinite Q
  choose s hs using hρ
  let T : Q → Set V := fun a => (fun Y => -(s a).val + Y) ⁻¹' (S : Set V)
  have hunion : (L : Set V) = ⋃ a, T a := by
    ext Y
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · intro hY
      refine ⟨ρ ⟨Y, hY⟩, ?_⟩
      have h0 : ρ (⟨Y, hY⟩ - s (ρ ⟨Y, hY⟩)) = 0 := by rw [map_sub, hs, sub_self]
      have h1 := (hker _).mp h0
      change -(s (ρ ⟨Y, hY⟩)).val + Y ∈ S
      rw [neg_add_eq_sub]
      simpa using h1
    · rintro ⟨a, ha⟩
      have ha' : -(s a).val + Y ∈ S := ha
      have hL : -(s a).val + Y ∈ L := hSL ha'
      have := L.add_mem (s a).property hL
      simpa using this
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun Y ha hb => hab ?_
    have ha' : -(s a).val + Y ∈ S := ha
    have hb' : -(s b).val + Y ∈ S := hb
    have hd : (s b - s a : L).val ∈ S := by
      have := S.sub_mem ha' hb'
      have e : -(s a).val + Y - (-(s b).val + Y) = (s b - s a : L).val := by
        simp only [AddSubgroup.coe_sub]
        abel
      rwa [e] at this
    have h0 := (hker _).mpr hd
    rw [map_sub, hs, hs, sub_eq_zero] at h0
    exact h0.symm
  have hmeas : ∀ a, MeasurableSet (T a) := fun a => hS.preimage (measurable_const_add _)
  have hT : ∀ a, m (T a) = m (S : Set V) := fun a => measure_preimage_add m _ _
  rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype]
  simp only [hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The mass of the depth-zero lattice is the number of elements of the grade of
depth zero times the mass of the strict depth-zero lattice. -/
theorem lattice_measure_real {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {z : ToralPoint D ℚ}
    (hr : C.Realizes t) (hz : t.Position z) (f : C.Coordinates)
    (m : Measure (RationalLie.Space C.G)) [m.IsAddHaarMeasure] :
    m.real (f.lattice z 0 : Set (RationalLie.Space C.G)) =
      Nat.card (t.grade z 0) * m.real (f.strict z 0 : Set (RationalLie.Space C.G)) := by
  have : ContinuousAdd (RationalLie.Space C.G) := ModuleTopology.continuousAdd F _
  have : BorelSpace (RationalLie.Space C.G) := ⟨rfl⟩
  have : Finite (t.grade z 0) := finiteGrade t z 0
  have hS : MeasurableSet (f.strict z 0 : Set (RationalLie.Space C.G)) :=
    (latticeTopology f z 0).2.2.1.measurableSet
  have h := measure_eq_card_mul_of_surjective m (f.lattice z 0) (f.strict z 0)
    (f.strict_le z 0) hS (f.reduce z 0 t (hr.leading_range 0 hz f).le)
    (f.reduce_surjective z 0 t (hr.leading_range 0 hz f))
    (f.reduce_zero_iff z 0 t (hr.leading_range 0 hz f).le)
  simp only [Measure.real, h, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- The strict depth-zero lattice has positive finite mass. -/
theorem strict_measure_real_pos {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} (f : C.Coordinates) (z : ToralPoint D ℚ)
    (m : Measure (RationalLie.Space C.G)) [m.IsAddHaarMeasure] :
    0 < m.real (f.strict z 0 : Set (RationalLie.Space C.G)) := by
  have hT := latticeTopology f z 0
  have hpos : m (f.strict z 0 : Set (RationalLie.Space C.G)) ≠ 0 :=
    (hT.2.2.1.measure_pos m ⟨0, (f.strict z 0).zero_mem⟩).ne'
  exact ENNReal.toReal_pos hpos hT.2.2.2.1.measure_lt_top.ne

/-- **Reduction of the grade-kernel volume identity.** The products of lattice
masses and the proportionality of grade-kernel masses to strict lattice masses
give `GradeKernelVolumeStatement`. -/
theorem gradeKernelVolume_of_inputs (hprod : LatticeMassProductStatement.{i,x,y,r,u})
    (hmass : GradeKernelLieMassStatement.{i,x,y,r,u}) :
    GradeKernelVolumeStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v₀ z z' N hgood hrank hnorm hr hv₀ G₀ f hz hz'
  obtain ⟨ν, hν, hV⟩ := hmass hgood hrank hnorm hr hv₀ G₀ f hz hz'
  have := hν
  have hP := hprod hgood hrank hnorm hr hz hz' f ν
  rw [lattice_measure_real hr hz f ν, lattice_measure_real hr hz' f ν] at hP
  set a := ν.real (f.strict z 0 : Set (RationalLie.Space C.G))
  set a' := ν.real (f.strict z' 0 : Set (RationalLie.Space C.G))
  set n : ℝ := (Nat.card (t.grade z 0) : ℝ)
  set n' : ℝ := (Nat.card (t.grade z' 0) : ℝ)
  have ha : 0 < a := strict_measure_real_pos f z ν
  have ha' : 0 < a' := strict_measure_real_pos f z' ν
  have hsq : n * (a * a) = n' * (a' * a') := by linear_combination hP
  have hE : Real.sqrt n * a = Real.sqrt n' * a' := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_mul_self ha.le, Real.sqrt_mul_self ha'.le] at h
  have key : (G₀.gradeKernelVolume f hr hz * Real.sqrt n) * (a * a') =
      (G₀.gradeKernelVolume f hr hz' * Real.sqrt n') * (a * a') := by
    linear_combination (Real.sqrt n * a) * hV + (G₀.gradeKernelVolume f hr hz' * a) * hE
  exact mul_right_cancel₀ (mul_pos ha ha').ne' key

end Langlands.Endoscopy.Weighted.Facet
