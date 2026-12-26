import Langlands.Endoscopy.Generic.AdjointChart
import Langlands.Endoscopy.Tempered.IsometryExponentialProof
import Langlands.Endoscopy.Tempered.EvenTraceProof
import Langlands.Endoscopy.Tempered.UnitaryTraceProof
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Langlands.Analysis.UltrametricMatrixPower
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Mathlib.Analysis.Matrix.Normed

/-! # Invariant trace pairings and exponential charts for classical groups: proof -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter Tempered Tempered.TraceCartan HarmonicAnalysis.UnitConjugation QuasiSplitUnitary
  Shimura.KottwitzDual
open scoped _root_.Topology _root_.Matrix

/-- A nonzero multiple of a form with a triangular realization is symmetric and nondegenerate. -/
private theorem traceForm {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y]
    {β : LinearMap.BilinForm F Y} {b : CartanLines F} (c : Fˣ) (h : Realizes β b) :
    ((c : F) • β).IsSymm ∧ ((c : F) • β).Nondegenerate := by
  cases h with
  | blocks _ _ _ _ _ _ hs hl _ _ _ =>
    have hsym : ((c : F) • β).IsSymm := ⟨fun x y => congrArg ((c : F) * ·) (hs.eq x y)⟩
    have hsep : ((c : F) • β).SeparatingLeft := fun x hx =>
      hl x fun y => (mul_eq_zero.mp (show (c : F) * β x y = 0 from hx y)).resolve_left c.ne_zero
    exact ⟨hsym, hsep, fun y hy => hsep y fun x => (hsym.eq y x).trans (hy x)⟩

/-- The trace of a product is unchanged by simultaneous conjugation. -/
private theorem traceConjProduct {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (g : (Matrix ι ι F)ˣ) (x y : Matrix ι ι F) :
    Matrix.trace (g.val * x * (g⁻¹).val * (g.val * y * (g⁻¹).val)) = Matrix.trace (x * y) := by
  have h : g.val * x * (g⁻¹).val * (g.val * y * (g⁻¹).val) =
      g.val * (x * y) * (g⁻¹).val := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [h, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

open scoped Matrix.Norms.Operator in
/-- The matrix exponential commutes with conjugation by a unit. -/
private theorem expConjMatrix {F ι : Type} [NontriviallyNormedField F] [CharZero F]
    [CompleteSpace F] [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι F)ˣ) (x : Matrix ι ι F) :
    NormedSpace.exp (g.val * x * (g⁻¹).val) = g.val * NormedSpace.exp x * (g⁻¹).val := by
  let E : Matrix ι ι F ≃ₐ[F] Matrix ι ι F :=
    MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct g)
  have h := map_exp_sub_one E x
  rw [map_sub, map_one, sub_left_inj] at h
  exact h.symm

/-- The Gram matrix of the even orthogonal form is invertible. -/
private theorem evenGramUnit {F : Type} [Field F] [CharZero F] (m : ℕ) (d : Fˣ) :
    IsUnit (EvenOrthogonal.gram m d) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hd := EvenOrthogonal.signed_det_gram m d
  rw [h, mul_zero] at hd
  exact (mul_ne_zero (by norm_num : (4 : F) ≠ 0) d.ne_zero) hd.symm

/-- An isometry of a form with invertible Gram matrix has determinant `1` unless it is `-1`. -/
private theorem detOne {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (Q : (Matrix ι ι F)ˣ) (u : Matrix ι ι F)
    (hd : u.det ≠ -1) (hu : uᵀ * Q.val * u = Q.val) : u.det = 1 := by
  have hQ : Q.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit).ne_zero
  have hm := congrArg Matrix.det hu
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hm
  have hs : u.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hQ
    rw [one_mul, sq, mul_assoc, mul_comm u.det Q.val.det, ← mul_assoc]
    exact hm
  exact (sq_eq_one_iff.mp hs).resolve_right hd

/-- Conjugate transposition as an `F`-linear map on matrices over the quadratic extension. -/
private def unitarySigma {F : Type} [Field F] (a : Fˣ) (n : ℕ) :
    Matrix (Fin n) (Fin n) (Extension a) →ₗ[F] Matrix (Fin n) (Fin n) (Extension a) where
  toFun X := Xᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' c X := by
    have h : star (algebraMap F (Extension a) c) = algebraMap F (Extension a) c :=
      (UnitaryRegular.conjugation a).commutes c
    change (c • X)ᴴ = c • Xᴴ
    rw [← IsScalarTower.algebraMap_smul (Extension a) c X, Matrix.conjTranspose_smul, h,
      IsScalarTower.algebraMap_smul]

section Charts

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
  { (inferInstance : Algebra F (Matrix ι ι E)) with
    norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix ι ι E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → E))
end

attribute [local instance] supRing supAlgebra supComplete

/-- An exponential chart at the identity of `evenPoints m d`. -/
private theorem evenChart (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ) :
    ∃ e : OpenPartialHomeomorph (EvenOrthogonal.lieSpace m d) (evenPoints m d),
      0 ∈ e.source ∧ e 0 = 1 ∧ ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val := by
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  let _ := LocalGalois.localNormedField_complete F
  let A := Matrix (EvenOrthogonal.Index m) (EvenOrthogonal.Index m) F
  let Q := (evenGramUnit m d).unit
  let σ : A →L[F] A := {
    toLinearMap := (Matrix.transposeLinearEquiv _ _ F F).toLinearMap
    cont := continuous_id.matrix_transpose }
  refine isometryExponential Q σ (EvenOrthogonal.lieSpace m d) (evenPoints m d)
    Matrix.transpose_one (fun x y => Matrix.transpose_mul x y) (fun _ => Iff.rfl) ?_
  have hc : Continuous (fun g : Aˣ => g.val.det) := Units.continuous_val.matrix_det
  have hd : ∀ᶠ g : Aˣ in 𝓝 1, g.val.det ≠ -1 :=
    hc.continuousAt.eventually (eventually_ne_nhds (by norm_num))
  filter_upwards [hd] with g hg
  exact ⟨And.left, fun h => ⟨h, detOne Q g.val hg h⟩⟩

/-- An exponential chart at the identity of the quasi-split unitary group. -/
private theorem unitaryChart (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))]
    (n : ℕ) :
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    ∃ e : OpenPartialHomeomorph (UnitaryRegular.lieSpace a n)
        (groupOf (UnitaryRegular.conjugation a) n),
      0 ∈ e.source ∧ e 0 = 1 ∧ ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let A := Matrix (Fin n) (Fin n) (Extension a)
  let σ : A →L[F] A := {
    toLinearMap := unitarySigma a n
    cont := LinearMap.continuous_of_finiteDimensional _ }
  exact isometryExponential (signedAntidiagonalUnit n (Extension a)) σ
    (UnitaryRegular.lieSpace a n) (groupOf (UnitaryRegular.conjugation a) n)
    Matrix.conjTranspose_one Matrix.conjTranspose_mul (fun _ => Iff.rfl)
    (Eventually.of_forall (unitary_mem a n))

end Charts

/-- Both scaled trace pairings are symmetric, nondegenerate and invariant; exponential
charts exist; and every exponential chart intertwines conjugation on its overlaps. -/
theorem adjointChart : AdjointChartStatement := by
  intro F _ _ _ _ _ c
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  constructor
  · intro m d G Y β
    let := evenLinearAdjoint m d
    obtain ⟨hs, hn⟩ := traceForm c (EvenOrthogonal.evenTrace F m d)
    refine ⟨hs, hn, fun g x y => congrArg ((c : F) * ·) (traceConjProduct g.val x.val y.val),
      evenChart F m d, ?_⟩
    intro e he g y hy hgy
    apply Subtype.ext
    apply Units.ext
    change (e (g • y)).val.val = g.val.val * (e y).val.val * (g.val⁻¹).val
    rw [he _ hgy, he _ hy]
    exact expConjMatrix g.val y.val
  · intro a _ n G Y β
    let := unitaryLinearAdjoint a n
    let := LocalField.FiniteExtension.normedField F (Extension a)
    let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    let : CompleteSpace (Extension a) := FiniteDimensional.complete F (Extension a)
    obtain ⟨hs, hn⟩ := traceForm c (UnitaryRegular.unitaryTrace F a n).2
    refine ⟨hs, hn, ?_, unitaryChart F a n, ?_⟩
    · intro g x y
      exact congrArg (fun z => (c : F) * (Algebra.trace F (Extension a) z / 2))
        (traceConjProduct g.val x.val y.val)
    · intro e he g y hy hgy
      apply Subtype.ext
      apply Units.ext
      change (e (g • y)).val.val = g.val.val * (e y).val.val * (g.val⁻¹).val
      rw [he _ hgy, he _ hy]
      exact expConjMatrix g.val y.val

end Langlands.Endoscopy.Generic
