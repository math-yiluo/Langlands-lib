import Langlands.Algebra.ReducedNormRegular
import Langlands.Global.AdelicDivisionPositiveCentre
import Langlands.Global.AdelicTracePoisson
import Langlands.Global.RankinSelberg.EqualAnalyticTheta

/-! # Poisson summation for two-sided translates by adelic algebra units -/

noncomputable section

open MeasureTheory NumberField
open scoped ENNReal Matrix NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Global.AdelicTracePoisson

open Langlands.Algebra Langlands.Automorphic.CuspidalWhittaker
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

section Basis

variable {K C : Type} [CommRing K] [Ring C] [Algebra K C]
  {d : ℕ} (β : Module.Basis (Fin d) K C)

/-- The row of coefficients of the functional `x ↦ c · Tr(L_(y*x))`. -/
private def traceRow (c : K) (y : C) : Matrix (Fin 1) (Fin d) K :=
  Matrix.of fun _ j => c * regularTrace K C (y * β j)

private theorem trace_sum (c : K) (y x : C) :
    c * regularTrace K C (y * x) = ∑ j, β.repr x j * traceRow β c y 0 j := by
  conv_lhs => rw [← β.sum_repr x, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  change c * (β.repr x j * regularTrace K C (y * β j)) =
    β.repr x j * (c * regularTrace K C (y * β j))
  ring

/-- Left multiplication followed by right multiplication. -/
private def multiplicationEquiv (u v : Cˣ) : C ≃ₗ[K] C :=
  (u.mulLeftLinearEquiv K C).trans (v.mulRightLinearEquiv K)

/-- The matrix of a linear equivalence acting on coordinate rows. -/
private def rowMatrix (e : C ≃ₗ[K] C) : Langlands.GeneralLinear d K where
  val := (LinearMap.toMatrix β β e.toLinearMap)ᵀ
  inv := (LinearMap.toMatrix β β e.symm.toLinearMap)ᵀ
  val_inv := by
    have h : e.symm.toLinearMap * e.toLinearMap = 1 :=
      LinearMap.ext fun x => e.symm_apply_apply x
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_mul, h,
      LinearMap.toMatrix_one, Matrix.transpose_one]
  inv_val := by
    have h : e.toLinearMap * e.symm.toLinearMap = 1 :=
      LinearMap.ext fun x => e.apply_symm_apply x
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_mul, h,
      LinearMap.toMatrix_one, Matrix.transpose_one]

private theorem traceRow_inv_mul (c : K) (u v : Cˣ) (y : C) :
    traceRow β c ((↑v⁻¹ : C) * y * (↑u⁻¹ : C)) =
      traceRow β c y * ((Langlands.GeneralLinear.inverseTranspose d K
        (rowMatrix β (multiplicationEquiv u v)) : Langlands.GeneralLinear d K) :
          Matrix (Fin d) (Fin d) K) := by
  let e : C ≃ₗ[K] C := multiplicationEquiv u v
  ext i j
  change c * regularTrace K C (((↑v⁻¹ : C) * y * (↑u⁻¹ : C)) * β j) =
    (traceRow β c y * ((LinearMap.toMatrix β β e.symm.toLinearMap)ᵀ)ᵀ) i j
  have h : regularTrace K C (((↑v⁻¹ : C) * y * (↑u⁻¹ : C)) * β j) =
      regularTrace K C (y * e.symm (β j)) := by
    change _ = regularTrace K C (y * ((↑u⁻¹ : C) * (β j * (↑v⁻¹ : C))))
    simpa only [mul_assoc] using
      regularTrace_mul_comm K C (↑v⁻¹ : C) (y * (↑u⁻¹ : C) * β j)
  rw [Matrix.transpose_transpose, h, trace_sum β c y (e.symm (β j)), Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.toMatrix_apply]
  exact mul_comm _ _

end Basis

section Adelic

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A] {d : ℕ} (b : Module.Basis (Fin d) F A)

local notation "A𝔸" => Adeles F ⊗[F] A
local notation "β" => b.baseChange (Adeles F)

omit [FiniteDimensional F A] in
/-- The two-sided multiplication map in basis coordinates, acting on rows from the right. -/
def multiplicationMatrix (u v : A𝔸ˣ) : AdelicGL F d :=
  rowMatrix β (multiplicationEquiv u v)

/-- Modulus of the linear map `x ↦ u*x*v` on the adelic algebra. -/
def multiplicationModulus (u v : A𝔸ˣ) : ℝ :=
  absDet F d (multiplicationMatrix b u v)

omit [FiniteDimensional F A] in
/-- The basis coordinates turn two-sided multiplication into the right action on rows. -/
theorem coordinates_mul (u v : A𝔸ˣ) (x : A𝔸) :
    coordinates b ((u : A𝔸) * x * (v : A𝔸)) =
      coordinates b x * (multiplicationMatrix b u v).val := by
  let e : A𝔸 ≃ₗ[Adeles F] A𝔸 := multiplicationEquiv u v
  ext i j
  change (β).repr (e x) j =
    (coordinates b x * (LinearMap.toMatrix β β e.toLinearMap)ᵀ) i j
  rw [Matrix.mul_apply]
  conv_lhs => rw [← (β).sum_repr x, map_sum, map_sum]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, map_smul, Finsupp.smul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rfl

omit [FiniteDimensional F A] in
/-- The multiplication matrices vary continuously with the two units. -/
theorem continuous_multiplicationMatrix [TopologicalSpace A𝔸]
    [IsModuleTopology (Adeles F) A𝔸] :
    Continuous (fun p : A𝔸ˣ × A𝔸ˣ => multiplicationMatrix b p.1 p.2) := by
  let : Module.Finite (Adeles F) A𝔸 := Module.Finite.of_basis β
  let : IsTopologicalRing A𝔸 := IsModuleTopology.isTopologicalRing (Adeles F) A𝔸
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_matrix
    intro i j
    change Continuous fun p : A𝔸ˣ × A𝔸ˣ =>
      ((LinearMap.toMatrix β β (multiplicationEquiv p.1 p.2).toLinearMap)ᵀ) i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply]
    change Continuous fun p : A𝔸ˣ × A𝔸ˣ => (β).repr ((p.1 : A𝔸) * β i * (p.2 : A𝔸)) j
    exact (IsModuleTopology.continuous_of_linearMap ((β).coord j)).comp
      (((Units.continuous_val.comp continuous_fst).mul continuous_const).mul
        (Units.continuous_val.comp continuous_snd))
  · apply continuous_matrix
    intro i j
    change Continuous fun p : A𝔸ˣ × A𝔸ˣ =>
      ((LinearMap.toMatrix β β (multiplicationEquiv p.1 p.2).symm.toLinearMap)ᵀ) i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply]
    change Continuous fun p : A𝔸ˣ × A𝔸ˣ =>
      (β).repr ((↑p.1⁻¹ : A𝔸) * (β i * (↑p.2⁻¹ : A𝔸))) j
    exact (IsModuleTopology.continuous_of_linearMap ((β).coord j)).comp
      ((Units.continuous_coe_inv.comp continuous_fst).mul
        (continuous_const.mul (Units.continuous_coe_inv.comp continuous_snd)))

omit [FiniteDimensional F A] in
/-- Appending a scalar to the right unit multiplies the row matrix by the scalar matrix. -/
theorem multiplicationMatrix_mul_scalar (u v : A𝔸ˣ) (a : Ideles F) :
    multiplicationMatrix b u (v * Units.map (algebraMap (Adeles F) A𝔸).toMonoidHom a) =
      AdelicGL.scalar F d a * multiplicationMatrix b u v := by
  apply Units.ext
  ext i j
  change ((LinearMap.toMatrix β β
      (multiplicationEquiv u (v * Units.map (algebraMap (Adeles F) A𝔸).toMonoidHom a)).toLinearMap)ᵀ)
        i j =
    (Matrix.scalar (Fin d) a.val * (LinearMap.toMatrix β β (multiplicationEquiv u v).toLinearMap)ᵀ)
      i j
  simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change (β).repr ((u : A𝔸) * β i * ((v : A𝔸) * algebraMap (Adeles F) A𝔸 a.val)) j =
    a.val * (β).repr ((u : A𝔸) * β i * (v : A𝔸)) j
  rw [← mul_assoc, ← _root_.Algebra.commutes, ← _root_.Algebra.smul_def, map_smul]
  rfl

private def rationalRowEquiv {Z : Type} [AddCommGroup Z] [Module F Z]
    (bZ : Module.Basis (Fin d) F Z) : Z ≃ RatRow F d :=
  bZ.equivFun.toEquiv.trans
    { toFun := fun f => Matrix.of (fun _ j => f j)
      invFun := fun M j => M 0 j
      left_inv := fun _ => rfl
      right_inv := fun M => by
        ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl }

omit [FiniteDimensional F A] in
private theorem coordinates_rat (x : A) :
    coordinates b ((1 : Adeles F) ⊗ₜ[F] x) = ratRow F d (rationalRowEquiv b x) := by
  ext i j
  change (β).equivFun ((1 : Adeles F) ⊗ₜ[F] x) j = algebraMap F (Adeles F) (b.equivFun x j)
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, _root_.Algebra.smul_def, mul_one]

omit [NumberField F] in
private theorem regularTrace_scalar_extension {L : Type} [CommRing L] [Algebra F L] (x : A) :
    regularTrace L (L ⊗[F] A) ((1 : L) ⊗ₜ[F] x) = algebraMap F L (regularTrace F A x) := by
  have h : LinearMap.mulLeft L ((1 : L) ⊗ₜ[F] x) = (LinearMap.mulLeft F x).baseChange L := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a y
    rw [LinearMap.mulLeft_apply, _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      LinearMap.baseChange_tmul, LinearMap.mulLeft_apply]
  rw [regularTrace_apply, h, LinearMap.trace_baseChange, regularTrace_apply]

omit [FiniteDimensional F A] in
private theorem traceFourier_eq_row (c : Fˣ) (ψ : AddChar (Adeles F) ℂ)
    (Φ : A𝔸 → ℂ) (y : A𝔸) :
    traceFourier b c ψ Φ y = fourierTransform F d ψ (fun X => Φ ((coordinates b).symm X))
      (traceRow β (algebraMap F (Adeles F) (c : F)) y) := by
  unfold traceFourier fourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  let x := (coordinates b).symm X
  let a := algebraMap F (Adeles F) (c : F)
  change Φ x * ψ (a * regularTrace (Adeles F) A𝔸 (y * x)) =
    Φ x * ψ (∑ j, X 0 j * traceRow β a y 0 j)
  have hx (j : Fin d) : (β).repr x j = X 0 j := by
    rw [← Module.Basis.equivFun_apply]
    exact congrArg (fun M : RowVector F d => M 0 j) ((coordinates b).apply_symm_apply X)
  rw [trace_sum β a y x]
  simp only [hx]

variable [IsSimpleRing A]

private def rationalTraceFrequency (c : Fˣ) : A ≃ RatRow F d :=
  (MulAction.toPerm c).trans ((regularTraceDual F A).toEquiv.trans (rationalRowEquiv b.dualBasis))

private theorem traceRow_rat (c : Fˣ) (y : A) :
    traceRow β (algebraMap F (Adeles F) (c : F)) ((1 : Adeles F) ⊗ₜ[F] y) =
      ratRow F d (rationalTraceFrequency b c y) := by
  ext i j
  change algebraMap F (Adeles F) (c : F) * regularTrace (Adeles F) A𝔸
        (((1 : Adeles F) ⊗ₜ[F] y) * β j) =
    algebraMap F (Adeles F) (b.dualBasis.equivFun (regularTraceDual F A ((c : F) • y)) j)
  rw [Module.Basis.baseChange_apply, _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    regularTrace_scalar_extension, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr,
    regularTraceDual_apply, smul_mul_assoc, map_smul, smul_eq_mul,
    map_mul (algebraMap F (Adeles F))]

include b in
/-- The two regular multiplication maps have equal determinant on the scalar extension.
Their matrices are adjoint for the regular trace form, whose determinant is a unit. -/
private theorem det_mulRight_eq_det_mulLeft (x : A𝔸) :
    LinearMap.det (LinearMap.mulRight (Adeles F) x) =
      LinearMap.det (LinearMap.mulLeft (Adeles F) x) := by
  let t := regularTraceForm (Adeles F) A𝔸
  let J := t.toMatrix β
  let J₀ := (regularTraceForm F A).toMatrix b
  have hJ : J = J₀.map (algebraMap F (Adeles F)) := by
    ext i j
    change (regularTraceForm (Adeles F) A𝔸).toMatrix β i j =
      algebraMap F (Adeles F) ((regularTraceForm F A).toMatrix b i j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
      regularTraceForm_apply, regularTraceForm_apply, Module.Basis.baseChange_apply,
      Module.Basis.baseChange_apply, _root_.Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, regularTrace_scalar_extension]
  have hJdet : IsUnit J.det := by
    rw [hJ]
    change IsUnit (((algebraMap F (Adeles F)).mapMatrix J₀).det)
    rw [← RingHom.map_det (algebraMap F (Adeles F))]
    exact (isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
      (regularTraceForm_nondegenerate F A))).map (algebraMap F (Adeles F))
  have h : t.compLeft (LinearMap.mulRight (Adeles F) x) =
      t.compRight (LinearMap.mulLeft (Adeles F) x) := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    change regularTrace (Adeles F) A𝔸 (y * x * z) = regularTrace (Adeles F) A𝔸 (y * (x * z))
    rw [mul_assoc]
  have hdet := congrArg (fun f : LinearMap.BilinForm (Adeles F) A𝔸 => (f.toMatrix β).det) h
  rw [LinearMap.BilinForm.toMatrix_compLeft, LinearMap.BilinForm.toMatrix_compRight,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    LinearMap.det_toMatrix, mul_comm ((t.toMatrix β).det)] at hdet
  exact hJdet.mul_left_injective hdet

variable [_root_.Algebra.IsCentral F A]

/-- The idelic absolute value of the reduced norm of an adelic algebra unit. -/
def adelicReducedNormAbs (u : A𝔸ˣ) : ℝ :=
  ((IdeleAbsoluteValue.full F (CentralSimple.reducedNormUnits F A (Adeles F) u) : ℝ≥0) : ℝ)

/-- The additive modulus of `x ↦ u*x*v` is the product of the reduced norms of `u` and `v`
in idelic absolute value, each raised to the reduced degree of the algebra. -/
theorem multiplicationModulus_eq_reducedNorm (u v : A𝔸ˣ) :
    multiplicationModulus b u v =
      adelicReducedNormAbs u ^ CentralSimple.reducedDegree F A *
        adelicReducedNormAbs v ^ CentralSimple.reducedDegree F A := by
  let e : A𝔸 ≃ₗ[Adeles F] A𝔸 := multiplicationEquiv u v
  have h : AdelicGL.determinant F d (rowMatrix β e) =
      (CentralSimple.reducedNormUnits F A (Adeles F) u) ^ CentralSimple.reducedDegree F A *
        (CentralSimple.reducedNormUnits F A (Adeles F) v) ^ CentralSimple.reducedDegree F A := by
    apply Units.ext
    change ((LinearMap.toMatrix β β e.toLinearMap)ᵀ).det = _
    rw [Matrix.det_transpose, LinearMap.det_toMatrix]
    change LinearMap.det (LinearMap.mulRight (Adeles F) (v : A𝔸) *
      LinearMap.mulLeft (Adeles F) (u : A𝔸)) = _
    rw [map_mul (LinearMap.det : Module.End (Adeles F) A𝔸 →* Adeles F),
      det_mulRight_eq_det_mulLeft b, mul_comm]
    change _root_.Algebra.norm (Adeles F) (u : A𝔸) * _root_.Algebra.norm (Adeles F) (v : A𝔸) = _
    simp only [CentralSimple.norm_eq_reducedNorm_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      CentralSimple.reducedNormUnits_val]
  change ((IdeleAbsoluteValue.full F (AdelicGL.determinant F d (rowMatrix β e)) : ℝ≥0) : ℝ) = _
  rw [h]
  simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, NNReal.coe_mul,
    NNReal.coe_pow, adelicReducedNormAbs]

end Adelic

section NormOne

open _root_.CategoryTheory GroupScheme AdelicGroupPoints
open scoped CategoryTheory.MonObj

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A] [IsSimpleRing A] [_root_.Algebra.IsCentral F A]

local notation "R" => Adeles F
local notation "B" => Adeles F ⊗[F] A
local notation "b" => Module.finBasis F A
local notation "d" => Module.finrank F A
local notation "n" => CentralSimple.reducedDegree F A
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "D₀" => GroupScheme.GeneralLinear.groupScheme (Fin (Module.finrank F A))
  (CommRingCat.of F)
local notation "e" => FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of F R)

/-- Every point of the canonical norm-one group has reduced norm of idelic
absolute value one. -/
theorem adelicReducedNormAbs_eq_one_of_mem_normOne (g : AdelicGroupPoints F D)
    (hg : g ∈ normOneSubgroup F D) :
    adelicReducedNormAbs (e g) = 1 := by
  let ρ := FiniteAlgebraUnits.rightRegularRepresentation b
  have hg₀ := (mapNormOne F D D₀ ρ ⟨g, hg⟩).property
  rw [GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm, MonoidHom.mem_ker] at hg₀
  change IdeleAbsoluteValue.full F
    (AdelicGL.determinant F d (ρ.affineMatrix (CommAlgCat.of F R) g)) = 1 at hg₀
  have hdet : AdelicGL.determinant F d (ρ.affineMatrix (CommAlgCat.of F R) g) =
      (CentralSimple.reducedNormUnits F A R (e g)⁻¹) ^ n := by
    rw [FiniteAlgebraUnits.affineMatrix_rightRegularRepresentation]
    apply Units.ext
    change (FiniteAlgebraUnits.rightMulMatrix b R ((e g)⁻¹ : Bˣ).val).det = _
    rw [FiniteAlgebraUnits.rightMulMatrix, LinearMap.det_toMatrix, det_mulRight_eq_det_mulLeft b]
    change _root_.Algebra.norm R ((e g)⁻¹ : Bˣ).val = (CentralSimple.reducedNormUnits F A R
      (e g)⁻¹).val ^ n
    rw [CentralSimple.norm_eq_reducedNorm_pow, CentralSimple.reducedNormUnits_val]
  rw [hdet, map_pow] at hg₀
  have hp := congrArg Units.val hg₀
  change (IdeleAbsoluteValue.full F (CentralSimple.reducedNormUnits F A R (e g)⁻¹)).val ^ n =
    1 at hp
  have h := (pow_eq_one_iff_of_nonneg zero_le (CentralSimple.reducedDegree_pos F A).ne').1 hp
  have hi : IdeleAbsoluteValue.full F (CentralSimple.reducedNormUnits F A R (e g)⁻¹) = 1 :=
    Units.ext h
  rw [map_inv, map_inv, inv_eq_one] at hi
  simp only [adelicReducedNormAbs, hi, Units.val_one, NNReal.coe_one]

/-- On the positive archimedean scalar subgroup the reduced norm absolute value
is the scalar raised to the reduced degree times the field degree. -/
theorem adelicReducedNormAbs_divisionPositiveScalar (a : NNRealˣ) :
    adelicReducedNormAbs (e (divisionPositiveScalar F A a)) =
      ((a : NNReal) : ℝ) ^ (Module.finrank ℚ F * n) := by
  let t := PositiveRealIdeles.full F a
  have he : e (divisionPositiveScalar F A a) =
      Units.map (algebraMap R B).toMonoidHom t := MulEquiv.apply_symm_apply _ _
  have hn : CentralSimple.reducedNormUnits F A R (e (divisionPositiveScalar F A a)) = t ^ n := by
    rw [he]
    apply Units.ext
    change CentralSimple.reducedNorm F A R (algebraMap R B t.val) = t.val ^ n
    exact CentralSimple.reducedNorm_scalar F A R t.val
  unfold adelicReducedNormAbs
  rw [hn, map_pow, PositiveRealIdeles.absoluteValue_full, ← pow_mul]
  simp only [Units.val_pow_eq_pow_val, NNReal.coe_pow]

end NormOne

/-- Poisson summation for the two-sided translate of an adelic test function by units.
The reflected sum uses the two inverse units in reversed positions and the inverse modulus. -/
def AdelicTracePoissonDilationStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSimpleRing A] (d : ℕ) (b : Module.Basis (Fin d) F A)
    (c : Fˣ) (ψ : AddChar (Adeles F) ℂ) (Φ : (Adeles F ⊗[F] A) → ℂ)
    (u v : (Adeles F ⊗[F] A)ˣ),
    IsStandardAdditiveCharacter F ψ →
    (fun X => Φ ((coordinates b).symm X)) ∈ schwartzBruhat F d →
    HasSum (fun y : A => ((multiplicationModulus b u v)⁻¹ : ℂ) *
      traceFourier b c ψ Φ
        ((↑v⁻¹ : Adeles F ⊗[F] A) * ((1 : Adeles F) ⊗ₜ[F] y) * (↑u⁻¹ : Adeles F ⊗[F] A)))
      (∑' x : A, Φ ((u : Adeles F ⊗[F] A) * ((1 : Adeles F) ⊗ₜ[F] x) *
        (v : Adeles F ⊗[F] A)))

/-- The trace pairing exchanges right multiplication and left multiplication. In basis
coordinates, this is the inverse transpose in the adelic row Poisson identity. -/
theorem adelicTracePoissonDilation : AdelicTracePoissonDilationStatement := by
  intro F A _ _ _ _ _ _ d b c ψ Φ u v hψ hΦ
  let : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let f : RowVector F d → ℂ := fun X => Φ ((coordinates b).symm X)
  let g := multiplicationMatrix b u v
  have h := hasSum_poisson_mul F d ψ hψ (Φ := f) hΦ g
  have h' := (rationalTraceFrequency b c).hasSum_iff.mpr h
  have hpoint (y : A) :
      fourierTransform F d ψ f
        (ratRow F d (rationalTraceFrequency b c y) *
          ((Langlands.GeneralLinear.inverseTranspose d (Adeles F) g : AdelicGL F d) :
            Matrix (Fin d) (Fin d) (Adeles F))) =
        traceFourier b c ψ Φ
          ((↑v⁻¹ : Adeles F ⊗[F] A) * ((1 : Adeles F) ⊗ₜ[F] y) * (↑u⁻¹ : Adeles F ⊗[F] A)) := by
    rw [traceFourier_eq_row, traceRow_inv_mul, traceRow_rat]
    rfl
  have hsum : (∑' C : RatRow F d, f (ratRow F d C * g.val)) =
      ∑' x : A, Φ ((u : Adeles F ⊗[F] A) * ((1 : Adeles F) ⊗ₜ[F] x) * (v : Adeles F ⊗[F] A)) := by
    rw [← (rationalRowEquiv b).tsum_eq (fun C => f (ratRow F d C * g.val))]
    congr 1
    funext x
    change Φ ((coordinates b).symm (ratRow F d (rationalRowEquiv b x) * g.val)) = _
    rw [← coordinates_rat b x, ← coordinates_mul b u v, LinearEquiv.symm_apply_apply]
  rw [hsum] at h'
  simpa only [Function.comp_def, hpoint, multiplicationModulus] using h'

section Theta

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A] {d : ℕ} (b : Module.Basis (Fin d) F A)

local notation "A𝔸" => Adeles F ⊗[F] A

omit [FiniteDimensional F A] in
/-- The two-sided translates of a Schwartz–Bruhat function are absolutely summable on the
rational lattice. -/
theorem summable_norm_dilatedRationalValues {Φ : A𝔸 → ℂ}
    (hΦ : (fun X => Φ ((coordinates b).symm X)) ∈ schwartzBruhat F d) (u v : A𝔸ˣ) :
    Summable fun x : A => ‖Φ ((u : A𝔸) * ((1 : Adeles F) ⊗ₜ[F] x) * (v : A𝔸))‖ := by
  let : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let f : RowVector F d → ℂ := fun X => Φ ((coordinates b).symm X)
  let g := multiplicationMatrix b u v
  have hdom : IsRowDominated F d f := (schwartzBruhat_properties F d hΦ).2.2
  have h := summable_norm_periodization F d (hdom.comp_mul F d g) 0
  simp only [add_zero] at h
  have hsum := (rationalRowEquiv b).summable_iff.mpr h
  apply hsum.congr
  intro x
  change ‖Φ ((coordinates b).symm (ratRow F d (rationalRowEquiv b x) * g.val))‖ = _
  rw [← coordinates_rat b x, ← coordinates_mul b u v, LinearEquiv.symm_apply_apply]

/-- The theta sum over rational units between two adelic units. -/
def unitTheta (Φ : A𝔸 → ℂ) (u v : A𝔸ˣ) : ℂ :=
  ∑' x : Aˣ, Φ ((u : A𝔸) * ((1 : Adeles F) ⊗ₜ[F] (x : A)) * (v : A𝔸))

/-- The sum of the norms of the unit theta terms. -/
def unitThetaNorm (Φ : A𝔸 → ℂ) (u v : A𝔸ˣ) : ℝ≥0∞ :=
  ∑' x : Aˣ, ‖Φ ((u : A𝔸) * ((1 : Adeles F) ⊗ₜ[F] (x : A)) * (v : A𝔸))‖ₑ

private theorem tsum_nonzero_add_zero {f : A → ℂ} (h : Summable f) :
    (∑' x : {x : A // x ≠ 0}, f x) + f 0 = ∑' x : A, f x := by
  classical
  have hs : ((↑({0} : Finset A) : Set A))ᶜ = {x | x ≠ 0} := by
    ext x
    simp
  have he := h.sum_add_tsum_compl (s := {0})
  rw [Finset.sum_singleton, hs, add_comm] at he
  exact he

private def unitsNonzeroEquiv [Nontrivial A] (hdiv : ∀ x : A, x ≠ 0 → IsUnit x) :
    Aˣ ≃ {x : A // x ≠ 0} where
  toFun x := ⟨x, x.ne_zero⟩
  invFun x := (hdiv x x.property).unit
  left_inv x := Units.ext (hdiv (x : A) x.ne_zero).unit_spec
  right_inv x := Subtype.ext (hdiv x x.property).unit_spec

omit [FiniteDimensional F A] in
/-- The absolute unit theta series is the absolute series over nonzero rational rows. -/
theorem unitThetaNorm_eq_thetaNorm [Nontrivial A] (hdiv : ∀ x : A, x ≠ 0 → IsUnit x)
    (Φ : A𝔸 → ℂ) (u v : A𝔸ˣ) :
    unitThetaNorm Φ u v =
      thetaNorm F d (fun X => Φ ((coordinates b).symm X)) (multiplicationMatrix b u v) := by
  classical
  let f : A → ℝ≥0∞ := fun x => ‖Φ ((u : A𝔸) * ((1 : Adeles F) ⊗ₜ[F] x) * (v : A𝔸))‖ₑ
  let g : RatRow F d → ℝ≥0∞ := fun C => if C = 0 then 0 else
    ‖Φ ((coordinates b).symm (ratRow F d C * (multiplicationMatrix b u v).val))‖ₑ
  have hzero : rationalRowEquiv b 0 = 0 := by
    ext i j
    exact congrFun (map_zero b.equivFun) j
  change (∑' x : Aˣ, f (x : A)) = ∑' C, g C
  calc
    _ = ∑' x : {x : A // x ≠ 0}, f x := (unitsNonzeroEquiv hdiv).tsum_eq _
    _ = ∑' x : A, if x = 0 then 0 else f x := by
      refine (tsum_subtype {x : A | x ≠ 0} f).trans ?_
      apply tsum_congr
      intro x
      by_cases h : x = 0 <;> simp [h]
    _ = ∑' C, g C := by
      rw [← (rationalRowEquiv b).tsum_eq g]
      apply tsum_congr
      intro x
      have h : rationalRowEquiv b x = 0 ↔ x = 0 :=
        hzero ▸ (rationalRowEquiv b).injective.eq_iff
      simp only [g, h, ← coordinates_rat, ← coordinates_mul, LinearEquiv.symm_apply_apply, f]

variable [IsSimpleRing A] [_root_.Algebra.IsCentral F A]

/-- On a division algebra the rational unit theta kernel has only the zero term removed.
The reduced norm computes the inverse modulus in its reflected identity. -/
theorem unitTheta_reflection (hdiv : ∀ x : A, x ≠ 0 → IsUnit x)
    {c : Fˣ} {ψ : AddChar (Adeles F) ℂ} (hψ : IsStandardAdditiveCharacter F ψ)
    {Φ : A𝔸 → ℂ} (hΦ : (fun X => Φ ((coordinates b).symm X)) ∈ schwartzBruhat F d)
    (u v : A𝔸ˣ) :
    unitTheta Φ u v + Φ 0 =
      (((adelicReducedNormAbs u ^ CentralSimple.reducedDegree F A *
        adelicReducedNormAbs v ^ CentralSimple.reducedDegree F A)⁻¹ : ℝ) : ℂ) *
        (unitTheta (traceFourier b c ψ Φ) v⁻¹ u⁻¹ + traceFourier b c ψ Φ 0) := by
  let f : A → ℂ := fun x => Φ ((u : A𝔸) * ((1 : Adeles F) ⊗ₜ[F] x) * (v : A𝔸))
  let g : A → ℂ := fun x => traceFourier b c ψ Φ
    ((↑v⁻¹ : A𝔸) * ((1 : Adeles F) ⊗ₜ[F] x) * (↑u⁻¹ : A𝔸))
  let a : ℂ := ((multiplicationModulus b u v : ℝ) : ℂ)⁻¹
  have hsum : HasSum (fun x => a * g x) (∑' x, f x) :=
    adelicTracePoissonDilation F A d b c ψ Φ u v hψ hΦ
  have hf : Summable f := (summable_norm_dilatedRationalValues b hΦ u v).of_norm
  have h₀ : unitTheta Φ u v + Φ 0 = ∑' x, f x := by
    change (∑' x : Aˣ, f (x : A)) + Φ 0 = _
    have he : (∑' x : Aˣ, f (x : A)) = ∑' x : {x : A // x ≠ 0}, f x :=
      (unitsNonzeroEquiv hdiv).tsum_eq (fun x => f x)
    rw [he]
    simpa only [f, TensorProduct.tmul_zero, mul_zero, zero_mul] using tsum_nonzero_add_zero hf
  have h₁ : a * (unitTheta (traceFourier b c ψ Φ) v⁻¹ u⁻¹ + traceFourier b c ψ Φ 0) =
      ∑' x, a * g x := by
    change a * ((∑' x : Aˣ, g (x : A)) + traceFourier b c ψ Φ 0) = _
    have he : (∑' x : Aˣ, a * g (x : A)) = ∑' x : {x : A // x ≠ 0}, a * g x :=
      (unitsNonzeroEquiv hdiv).tsum_eq (fun x => a * g x)
    rw [mul_add, ← tsum_mul_left, he]
    simpa only [g, TensorProduct.tmul_zero, mul_zero, zero_mul] using
      tsum_nonzero_add_zero hsum.summable
  have h := h₀.trans (hsum.tsum_eq.symm.trans h₁.symm)
  simpa only [a, multiplicationModulus_eq_reducedNorm b, Complex.ofReal_inv] using h

end Theta

end Langlands.Global.AdelicTracePoisson
