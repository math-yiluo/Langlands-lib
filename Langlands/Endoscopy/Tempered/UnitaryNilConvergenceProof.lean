import Langlands.Endoscopy.Tempered.UnitaryNilConvergenceStatement
import Langlands.Endoscopy.Tempered.UnitaryGradedCompactProof
import Langlands.Endoscopy.Tempered.IsometryExponentialProof
import Langlands.Endoscopy.Tempered.RelativeConvergenceProof
import Langlands.Endoscopy.Tempered.UnitaryTraceProof
import Langlands.Endoscopy.Tempered.RelativeWeightsProof
import Langlands.Endoscopy.Generic.UnitaryActionProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Convergence of nilpotent orbital integrals in unitary type -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open _root_.Matrix MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration
  Tempered HarmonicAnalysis Generic ActionOrbital Filter QuasiSplitUnitary Tempered.TraceCartan Generic.UnitaryLowerRank
open scoped _root_.Topology
namespace NilConvergence

open scoped _root_.Matrix

variable {F : Type} [Field F] {a : Fˣ} [Fact (¬ IsSquare (a : F))] {n : ℕ}

theorem comm (x : Mat a n) (hx : x ∈ lieSpace a n) (y : Mat a n) (hy : y ∈ lieSpace a n) :
    x * y - y * x ∈ lieSpace a n := by
  have hx : xᴴ * J a n = -(J a n * x) := eq_neg_of_add_eq_zero_left hx
  have hy : yᴴ * J a n = -(J a n * y) := eq_neg_of_add_eq_zero_left hy
  change (x * y - y * x)ᴴ * J a n + J a n * (x * y - y * x) = 0
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sub_mul, mul_assoc, mul_assoc, hx, hy, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
    hy, hx, neg_mul, neg_mul, neg_neg, neg_neg, mul_assoc, mul_assoc, mul_sub]
  abel

private theorem separating {c : CartanLines F} (h : TraceCartan.Realizes (lieTrace a n) c) :
    (lieTrace a n).SeparatingLeft := by
  cases h with
  | blocks _ _ _ _ _ _ _ h _ _ _ => exact h

def halfTrace (a : Fˣ) [Fact (¬ IsSquare (a : F))] : Extension a →ₗ[F] F where
  toFun z := Algebra.trace F (Extension a) z / 2
  map_add' u v := by rw [map_add, add_div]
  map_smul' c u := by simp [mul_div_assoc]

theorem nondegenerate [CharZero F] (z : Mat a n) (hz : z ∈ lieSpace a n)
    (h : ∀ y ∈ lieSpace a n, halfTrace a (z * y).trace = 0) : z = 0 := by
  have he : (⟨z, hz⟩ : lieSpace a n) = 0 :=
    separating (unitaryTrace F a n).2 _ (fun y => h y.val y.property)
  exact congrArg Subtype.val he

open scoped Matrix.Norms.Elementwise
attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField E]
  [IsUltrametricDist E]

private local instance supRing : NormedRing (Matrix ι ι E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι E)),
    (inferInstance : Ring (Matrix ι ι E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] :
    NormedAlgebra F (Matrix ι ι E) :=
  { (inferInstance : Algebra F (Matrix ι ι E)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix ι ι E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → E))
end

attribute [local instance] supRing supAlgebra supComplete

theorem chart [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    ∃ e : OpenPartialHomeomorph (lieSpace a n) (groupOf (conjugation a) n),
      0 ∈ e.source ∧ e 0 = 1 ∧ ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let : CompleteSpace (Extension a) := FiniteDimensional.complete F (Extension a)
  let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
  let : IsModuleTopology F (Mat a n) := isModuleTopology_matrix F _ _
  let Q := (gram_unit a n).unit
  let σ : Mat a n →L[F] Mat a n := {
    toLinearMap := sigma a n
    cont := continuous_of_linearMap' (sigma a n) }
  exact isometryExponential Q σ (lieSpace a n) (groupOf (conjugation a) n)
    Matrix.conjTranspose_one Matrix.conjTranspose_mul (fun _ => Iff.rfl)
    (Eventually.of_forall (unitary_mem a n))

end NilConvergence
open NilConvergence
attribute [local instance] unitaryAdjoint

set_option maxHeartbeats 2200000 in
/-- Apply the convergence criterion with the rational half-trace, then
construct a compatible quotient measure for the prescribed Haar measure. -/
theorem unitaryNilConvergence : UnitaryNilConvergenceStatement := by
  intro F _ _ _ _ _ a _ n G Y _ _ dg _ x hx
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let : CompleteSpace (Extension a) := FiniteDimensional.complete F (Extension a)
  let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
  obtain ⟨hlc, hsc, hY, hcont, -, hright⟩ := unitaryAction F a n
  have hgr : dg.IsMulRightInvariant := hright dg
  obtain ⟨h,f,hh,hf,-,hxf,hhx,hhf⟩ := triple a n x hx
  let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : Extension a)
  obtain ⟨ht,hi,hz,hd,hy⟩ := relativeWeights Y (halfTrace a) comm nondegenerate x
    ⟨h,hh⟩ ⟨f,hf⟩ hx hxf hhx hhf
  obtain ⟨P, hP, hc⟩ := unitaryGradedCompact F a n ⟨h,hh⟩ ht hi
  obtain ⟨e, he, h₀, hrep⟩ := chart a n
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
    exact relativeConvergence G Y e (fun _ _ => rfl) he h₀ hrep W P hP (halfTrace a)
      (continuous_of_linearMap' _) comm hd x hz hy dg dh ν hν
  refine ⟨?_, hconv⟩
  let _ : MeasurableSpace H := _root_.borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient H) := _root_.borel _
  let _ : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let dh : Measure H := Measure.haar
  have hr : dh.IsMulRightInvariant := (unitaryOrbit F a n x).1 dh
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hs dg dh
  obtain ⟨hf, D, hD⟩ := hconv dh ν hν
  exact ⟨D, inferInstance, inferInstance, ν, ⟨inferInstance, inferInstance, inferInstance, dh,
    inferInstance, hr, hν⟩, hf, hD⟩

end Langlands.Endoscopy.UnitaryRegular
