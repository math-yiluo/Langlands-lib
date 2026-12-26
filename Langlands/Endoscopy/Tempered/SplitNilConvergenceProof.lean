import Langlands.Endoscopy.Tempered.SplitNilConvergenceStatement
import Langlands.Endoscopy.Tempered.FilteredConvergenceProof
import Langlands.Endoscopy.Tempered.GradedCompactProof
import Langlands.Endoscopy.Tempered.SplitExponentialProof
import Langlands.Endoscopy.Tempered.SplitOrbitScalingProof
import Langlands.Endoscopy.Tempered.SplitTraceProof
import Langlands.Endoscopy.Generic.SkewGradingProof
import Langlands.Endoscopy.Generic.SplitStabilizerUnimodularProof
import Langlands.Endoscopy.Classical.SplitBCIwasawaProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.LocalField.Normalization.Proof

/-! # Existence and convergence of nilpotent orbital distributions in types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open _root_.Matrix MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration
  Tempered HarmonicAnalysis
namespace NilConvergence

variable {F : Type} [Field F] {b : Family} {n : ℕ}

private theorem nonsingular : (form b n F).Nondegenerate := by
  intro v hv
  ext j
  have h := hv (Pi.single j.rev 1)
  rw [form_single_right, Fin.rev_rev, mul_one] at h
  exact (mul_eq_zero.mp h).resolve_right (Units.ne_zero _)

private theorem middle (z : Index b n → F) (hz : form b n F z z = 0)
    (hm : ∀ j : Index b n, j.val < n → z j = 0 ∧ z j.rev = 0) : z = 0 := by
  by_contra h
  obtain ⟨a, ha, hza⟩ := exists_ne_rev h hz
  apply hza
  by_cases he : a.val < n
  · exact (hm a he).1
  have hs : size b n ≤ 2 * n + 1 := by cases b <;> simp [size]
  have har : a.rev.val < n := by
    have hne : a.val ≠ a.rev.val := fun e => ha (Fin.ext e)
    rw [Fin.val_rev] at hne ⊢
    omega
  simpa using (hm a.rev har).2

private theorem comm (z : Mat b n F) (hz : z ∈ lieSpace b n F) (y : Mat b n F)
    (hy : y ∈ lieSpace b n F) : z * y - y * z ∈ lieSpace b n F := by
  let B := gram b n F
  have h₁ : zᵀ * B = -(B * z) := eq_neg_of_add_eq_zero_left hz
  have h₂ : yᵀ * B = -(B * y) := eq_neg_of_add_eq_zero_left hy
  change (z * y - y * z)ᵀ * B + B * (z * y - y * z) = 0
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc zᵀ,
    h₁, h₂, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h₂, h₁]
  simp only [neg_mul, neg_neg, mul_sub, mul_assoc, sub_add_sub_cancel, sub_self]

private theorem separating {c : CartanLines F} (h : TraceCartan.Realizes (lieTrace b n F) c) :
    (lieTrace b n F).SeparatingLeft := by
  cases h with
  | blocks _ _ _ _ _ _ _ h _ _ _ => exact h

private theorem nondegenerate [CharZero F] (z : Mat b n F) (hz : z ∈ lieSpace b n F)
    (h : ∀ y ∈ lieSpace b n F, (z * y).trace = 0) : z = 0 := by
  have he : (⟨z, hz⟩ : lieSpace b n F) = 0 :=
    separating (splitTrace F b n) _ (fun y => h y.val y.property)
  exact congrArg Subtype.val he

private theorem raises {W : ℤ → Submodule F (Index b n → F)} {x : lieSpace b n F}
    (hr : ∀ i : ℤ, ∀ v ∈ W i, x.val *ᵥ v ∈ W (i + 2)) : x ∈ weightStep W (lieSpace b n F) 2 := by
  intro a
  change gradeAtLeast W a ≤ (gradeAtLeast W (a + 2)).comap x.val.mulVecLin
  refine iSup_le fun i v hv => ?_
  exact (le_iSup (fun j : {j : ℤ // a + 2 ≤ j} => W j.val)
    ⟨i.val + 2, add_le_add_left i.property _⟩) (hr i.val v hv)

section
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

private theorem canonical {p : ℕ} [Fact p.Prime] (K : PadicField.{0} p) (b : Family) (n : ℕ)
    (W : ℤ → Submodule K.Carrier (Index b n → K.Carrier)) (ht : (⨆ i, W i) = ⊤)
    (hi : iSupIndep W) (ho : ∀ i j, i + j ≠ 0 → ∀ u ∈ W i, ∀ v ∈ W j,
      u ⬝ᵥ gram b n K.Carrier *ᵥ v = 0) :
    ∃ P : Subgroup (points b n K.Carrier), (∀ g, g ∈ P ↔ g.val.val ∈ weightMaps W 0) ∧
      CompactSpace (LeftQuotient P) := by
  let _ := padic_charZero K
  exact gradedCompact (coordinates b n K.Carrier) (integralModel K b n)
    (isCompact_integralModel K b n) (reducesLines K b n) nonsingular middle W ht hi ho
end

private theorem compact {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p}
    (T : K.TopologicalData) (b : Family) (n : ℕ)
    (W : ℤ → Submodule K.Carrier (Index b n → K.Carrier)) (ht : (⨆ i, W i) = ⊤)
    (hi : iSupIndep W) (ho : ∀ i j, i + j ≠ 0 → ∀ u ∈ W i, ∀ v ∈ W j,
      u ⬝ᵥ gram b n K.Carrier *ᵥ v = 0) :
    letI := T.topology
    ∃ P : Subgroup (points b n K.Carrier), (∀ g, g ∈ P ↔ g.val.val ∈ weightMaps W 0) ∧
      CompactSpace (LeftQuotient P) := by
  rw [T.topology_eq_canonicalModule.trans K.canonicalTopologicalData.topology_eq_canonicalModule.symm]
  exact canonical K b n W ht hi ho

end NilConvergence
open NilConvergence
attribute [local instance] adjointAction

set_option maxHeartbeats 1600000 in
/-- Use the skew grading for the given nilpotent element and integrate on its orbit. -/
theorem splitNilConvergence : SplitNilConvergenceStatement := by
  intro p _ K T F b n G Y _ _ dg _ _ x hx
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  let _ : LocallyCompactSpace G := locallyCompact_points b n F
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  have hB : IsUnit (gram b n F) := by
    rw [← coe_gramUnit]
    exact (gramUnit b n F).isUnit
  obtain ⟨h, hh, -, ht, hi, hr, ho, hp⟩ := Generic.skewGrading (gram b n F) x.val hB
    (Generic.split_gram_transpose F b n) hx x.property
  let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : F)
  obtain ⟨P, hP, hc⟩ := NilConvergence.compact T b n W ht hi ho
  let z : weightStep W (lieSpace b n F) 2 := ⟨x, raises (x := x) (W := W) hr⟩
  obtain ⟨hl, hw⟩ := filteredDensity (lieSpace b n F) ⟨h, hh⟩ comm nondegenerate ht z hp
  obtain ⟨e, _, he, h₀, hrep, _⟩ := splitExponential b n F
  let H := stabilizer G x
  have hs : IsClosed (H : Set G) := by
    rw [show H = _ from OrbitScaling.stab_eq x]
    have h : Continuous (fun g : G => g.val.val) := Units.continuous_val.comp continuous_subtype_val
    exact isClosed_eq (h.mul continuous_const) (continuous_const.mul h)
  let _ : LocallyCompactSpace H := hs.locallyCompactSpace
  have : dg.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : MeasurableSpace Y := _root_.borel _
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : MeasurableSpace H := _root_.borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient H) := _root_.borel _
  let _ : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let dh : Measure H := Measure.haar
  have hr : dh.IsMulRightInvariant := Generic.splitStabilizerUnimodular F b n x dh
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hs dg dh
  obtain ⟨hf, D, hD⟩ := filteredConvergence G (lieSpace b n F) e (fun _ _ => rfl)
    he h₀ hrep W P hP z hl hw dg dh ν hν
  exact ⟨D, inferInstance, inferInstance, ν, ⟨inferInstance, inferInstance, inferInstance, dh,
    inferInstance, hr, hν⟩, hf, hD⟩

end Langlands.Endoscopy.SplitBC
