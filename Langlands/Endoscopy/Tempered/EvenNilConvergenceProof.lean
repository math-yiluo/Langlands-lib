import Langlands.Endoscopy.Tempered.EvenNilConvergenceStatement
import Langlands.Endoscopy.Tempered.EvenGradedCompactProof
import Langlands.Endoscopy.Tempered.IsometryExponentialProof
import Langlands.Endoscopy.Tempered.FilteredConvergenceProof
import Langlands.Endoscopy.Tempered.EvenTraceProof
import Langlands.Endoscopy.Generic.SkewGradingProof
import Langlands.Endoscopy.Generic.EvenActionProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Convergence of nilpotent orbital integrals in even orthogonal type -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration
  Tempered HarmonicAnalysis Generic ActionOrbital Filter
open scoped _root_.Topology
namespace NilConvergence

variable {F : Type} [Field F] {m : ℕ} {d : Fˣ}

/-- The skew subspace `lieSpace m d` is closed under commutators. -/
theorem comm (z : Matrix (Index m) (Index m) F) (hz : z ∈ lieSpace m d) (y : Matrix (Index m) (Index m) F)
    (hy : y ∈ lieSpace m d) : z * y - y * z ∈ lieSpace m d := by
  let B := gram m d
  have h₁ : zᵀ * B = -(B * z) := eq_neg_of_add_eq_zero_left hz
  have h₂ : yᵀ * B = -(B * y) := eq_neg_of_add_eq_zero_left hy
  change (z * y - y * z)ᵀ * B + B * (z * y - y * z) = 0
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc zᵀ,
    h₁, h₂, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h₂, h₁]
  simp only [neg_mul, neg_neg, mul_sub, mul_assoc, sub_add_sub_cancel, sub_self]

private theorem separating {c : CartanLines F} (h : TraceCartan.Realizes (lieTrace m d) c) :
    (lieTrace m d).SeparatingLeft := by
  cases h with
  | blocks _ _ _ _ _ _ _ h _ _ _ => exact h

/-- The trace pairing on the skew subspace `lieSpace m d` is nondegenerate. -/
theorem nondegenerate [CharZero F] (z : Matrix (Index m) (Index m) F) (hz : z ∈ lieSpace m d)
    (h : ∀ y ∈ lieSpace m d, (z * y).trace = 0) : z = 0 := by
  have he : (⟨z, hz⟩ : lieSpace m d) = 0 :=
    separating (evenTrace F m d) _ (fun y => h y.val y.property)
  exact congrArg Subtype.val he

private theorem raises {W : ℤ → Submodule F (Index m → F)} {x : lieSpace m d}
    (hr : ∀ i : ℤ, ∀ v ∈ W i, x.val *ᵥ v ∈ W (i + 2)) : x ∈ weightStep W (lieSpace m d) 2 := by
  intro a
  change gradeAtLeast W a ≤ (gradeAtLeast W (a + 2)).comap x.val.mulVecLin
  refine iSup_le fun i v hv => ?_
  exact (le_iSup (fun j : {j : ℤ // a + 2 ≤ j} => W j.val)
    ⟨i.val + 2, add_le_add_left i.property _⟩) (hr i.val v hv)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem det_one (Q : (Matrix ι ι F)ˣ) (u : Matrix ι ι F)
    (hd : u.det ≠ -1) (hu : uᵀ * Q.val * u = Q.val) : u.det = 1 := by
  have hQ : Q.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit).ne_zero
  have hm := congrArg Matrix.det hu
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hm
  have hs : u.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hQ
    rw [one_mul, sq, mul_assoc, mul_comm u.det Q.val.det, ← mul_assoc]
    exact hm
  exact (sq_eq_one_iff.mp hs).resolve_right hd

open scoped Matrix.Norms.Elementwise
attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField F]
  [IsUltrametricDist F]

private local instance supRing : NormedRing (Matrix ι ι F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι F)),
    (inferInstance : Ring (Matrix ι ι F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix ι ι F) :=
  { (inferInstance : Algebra F (Matrix ι ι F)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace F] :
    @CompleteSpace (Matrix ι ι F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → F))
end

attribute [local instance] supRing supAlgebra supComplete

/-- A local exponential chart at the identity of the determinant-one even orthogonal group
`evenPoints m d` over a nonarchimedean local field of characteristic zero: a partial
homeomorphism from the skew subspace sending `0` to `1` and given by the matrix exponential. -/
theorem chart {E : Type} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (m : ℕ) (d : Eˣ) :
    ∃ e : OpenPartialHomeomorph (lieSpace m d) (evenPoints m d), 0 ∈ e.source ∧ e 0 = 1 ∧
      ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val := by
  let _ := LocalGalois.localNormedField E
  let _ := LocalGalois.localNormedField_ultrametric E
  let _ := LocalGalois.localNormedField_complete E
  let A := Matrix (Index m) (Index m) E
  let Q := (EvenLowerRank.gram_unit m d).unit
  let σ : A →L[E] A := {
    toLinearMap := (Matrix.transposeLinearEquiv _ _ E E).toLinearMap
    cont := continuous_id.matrix_transpose }
  refine isometryExponential Q σ (lieSpace m d) (evenPoints m d) transpose_one
    (fun x y => transpose_mul x y) (fun _ => Iff.rfl) ?_
  have hc : Continuous (fun g : Aˣ => g.val.det) := Units.continuous_val.matrix_det
  have hd : ∀ᶠ g : Aˣ in 𝓝 1, g.val.det ≠ -1 :=
    hc.continuousAt.eventually (eventually_ne_nhds (by norm_num))
  filter_upwards [hd] with g hg
  exact ⟨And.left, fun h => ⟨h, det_one Q g.val hg h⟩⟩

end NilConvergence
open NilConvergence
attribute [local instance] evenAdjoint

set_option maxHeartbeats 1600000 in
/-- Apply the weight filtration criterion and construct the quotient measure. -/
theorem evenNilConvergence : EvenNilConvergenceStatement := by
  intro p _ K T F m d G Y _ _ dg _ x hx
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  obtain ⟨hlc, hsc, hY, hcont, -, hright⟩ := evenAction F m d
  have hgr : dg.IsMulRightInvariant := hright dg
  obtain ⟨h, hh, -, ht, hi, hr, ho, hp⟩ := skewGrading (gram m d) x.val
    (EvenLowerRank.gram_unit m d) (.inl (EvenLowerRank.gram_symm m d)) hx x.property
  let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : F)
  obtain ⟨P, hP, hc⟩ := evenGradedCompact T m d W ht hi ho
  let z : weightStep W (lieSpace m d) 2 := ⟨x, raises (x := x) (W := W) hr⟩
  obtain ⟨hl, hw⟩ := filteredDensity (lieSpace m d) ⟨h, hh⟩ comm nondegenerate ht z hp
  obtain ⟨e, he, h₀, hrep⟩ := chart m d
  let H := stabilizer G x
  have hs : IsClosed (H : Set G) := by
    change IsClosed {g : G | g • x = x}
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  let _ : LocallyCompactSpace H := hs.locallyCompactSpace
  have : dg.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : MeasurableSpace Y := _root_.borel _
  let _ : BorelSpace Y := ⟨rfl⟩
  have hconv :
      ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
        [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
        (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
        (ν : Measure (LeftQuotient H)),
        IsCompatible H dg dh ν →
        (∀ f : SchwartzBruhat Y, Integrable (orbitFunction G x f) ν) ∧
        ∃ D : Distribution Y, ∀ f : SchwartzBruhat Y, D f = orbitalIntegral G x ν f := by
    intro _ _ _ _ _ dh _ _ ν hν
    exact filteredConvergence G (lieSpace m d) e (fun _ _ => rfl) he h₀ hrep W P hP z hl hw
      dg dh ν hν
  refine ⟨?_, hconv⟩
  let _ : MeasurableSpace H := _root_.borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient H) := _root_.borel _
  let _ : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let dh : Measure H := Measure.haar
  have hr : dh.IsMulRightInvariant := (evenOrbit F m d x).1 dh
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hs dg dh
  obtain ⟨hf, D, hD⟩ := hconv dh ν hν
  exact ⟨D, inferInstance, inferInstance, ν, ⟨inferInstance, inferInstance, inferInstance, dh,
    inferInstance, hr, hν⟩, hf, hD⟩

end Langlands.Endoscopy.EvenOrthogonal
