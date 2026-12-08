import Langlands.Representation.RealReductive.UnitaryCartan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Haar mass of the centralizer of a regular torus point

Let `θ` be angles whose Vandermonde product `vandermonde ι n θ` is nonzero. The module
proves that the centralizer of `torusPoint θ` in `G = ∏_i U(p_i, n - p_i)` is the group of
diagonal matrices with entries in the unit circle (`mem_pointCentralizer_torusPoint_iff`),
that its Lie algebra `centralizerLie` is the space of diagonal matrices with imaginary entries
(`mem_centralizerLie_angleMatrices_iff`), and that the circle coordinates
`x ↦ diag(e^{i x})` on `(ℝ/2πℤ)^{ι × Fin n}` are a homeomorphism onto the centralizer
(`torusCoordinatesHomeomorph`). From this, a Haar measure on the centralizer with trace
density `c` (`OrbitMeasures`) is the push-forward of the standard measure on
`(ℝ/2πℤ)^{ι × Fin n}` multiplied by `c`; so `c > 0` and the centralizer has total mass
`c (2π)^{|ι| n}` (`OrbitMeasures.centralizer_univ_torusPoint`).
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Filter Topology Langlands.TraceFormula Set
open Langlands.Shimura

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

section Regular

omit [DecidableEq ι] in
/-- At angles with nonzero Vandermonde product, the circle points of each factor are
distinct. -/
theorem circlePoint_ne_of_vandermonde_ne_zero {θ : TorusAngles ι n}
    (hθ : vandermonde ι n θ ≠ 0) (i : ι) {k l : Fin n} (hkl : k ≠ l) :
    circlePoint (θ (i, k)) ≠ circlePoint (θ (i, l)) := by
  have key : ∀ {a b : Fin n}, a < b → circlePoint (θ (i, a)) ≠ circlePoint (θ (i, b)) := by
    intro a b hab heq
    apply hθ
    unfold vandermonde
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [hab, heq]
  rcases lt_or_gt_of_ne hkl with h | h
  · exact key h
  · exact fun heq => key h heq.symm

omit [DecidableEq ι] in
/-- A matrix tuple commuting with the angle matrices of regular angles is diagonal. -/
theorem apply_eq_zero_of_commute_angleMatrices {θ : TorusAngles ι n}
    (hθ : vandermonde ι n θ ≠ 0) {X : ProductMatrices ι n}
    (hX : angleMatrices ι n θ * X = X * angleMatrices ι n θ) (i : ι) {a b : Fin n}
    (hab : a ≠ b) : X i a b = 0 := by
  have h := congrFun (congrFun (congrFun hX i) a) b
  simp only [Pi.mul_apply, angleMatrices, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hne := circlePoint_ne_of_vandermonde_ne_zero hθ i hab
  have h0 : X i a b * (circlePoint (θ (i, a)) - circlePoint (θ (i, b))) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact h1
  · exact absurd (sub_eq_zero.mp h1) hne

end Regular

section Involution

variable (p : ι → ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem productUnitaryInvolution_apply (X : ProductMatrices ι n) (i : ι) (a b : Fin n) :
    productUnitaryInvolution ι n p X i a b =
      (if a.val < p i then 1 else -1) * star (X i b a) * (if b.val < p i then 1 else -1) :=
  ComplexMatrix.signatureAdjoint_entry n (p i) (X i) a b

omit [Fintype ι] [DecidableEq ι] in
theorem productUnitaryInvolution_apply_diag (X : ProductMatrices ι n) (i : ι) (a : Fin n) :
    productUnitaryInvolution ι n p X i a a = star (X i a a) := by
  rw [productUnitaryInvolution_apply]
  split_ifs <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem productUnitaryInvolution_apply_of_ne {X : ProductMatrices ι n} {i : ι} {a b : Fin n}
    (h : X i b a = 0) : productUnitaryInvolution ι n p X i a b = 0 := by
  rw [productUnitaryInvolution_apply, h, star_zero, mul_zero, zero_mul]

end Involution

section CircleTorus

variable (ι n)

/-- The diagonal matrices with entries in the unit circle. -/
def circleMatrices (z : ι × Fin n → Circle) : ProductMatrices ι n :=
  fun i => Matrix.diagonal fun k => (z (i, k) : ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem circleMatrices_mul (z w : ι × Fin n → Circle) :
    circleMatrices ι n (z * w) = circleMatrices ι n z * circleMatrices ι n w := by
  funext i
  simp only [circleMatrices, Pi.mul_apply, Matrix.diagonal_mul_diagonal, Circle.coe_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem circleMatrices_one : circleMatrices ι n 1 = 1 := by
  funext i
  simp only [circleMatrices, Pi.one_apply, Circle.coe_one]
  exact Matrix.diagonal_one

/-- The diagonal unit with entries in the unit circle. -/
def circleUnit (z : ι × Fin n → Circle) : (ProductMatrices ι n)ˣ where
  val := circleMatrices ι n z
  inv := circleMatrices ι n z⁻¹
  val_inv := by rw [← circleMatrices_mul, mul_inv_cancel, circleMatrices_one]
  inv_val := by rw [← circleMatrices_mul, inv_mul_cancel, circleMatrices_one]

variable (p : ι → ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem circleUnit_mem (z : ι × Fin n → Circle) :
    circleUnit ι n z ∈ productUnitaryGroup ι n p := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext i
  ext a b
  change (circleMatrices ι n z i * productUnitaryInvolution ι n p (circleMatrices ι n z) i) a b =
    (1 : Matrix (Fin n) (Fin n) ℂ) a b
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      rw [productUnitaryInvolution_apply_diag]
      simp only [circleMatrices, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    · rw [productUnitaryInvolution_apply_of_ne p (by simp [circleMatrices, Ne.symm hab]),
        mul_zero, Matrix.one_apply_ne hab]
  · intro k _ hk
    simp [circleMatrices, Ne.symm hk]
  · simp

/-- The parametrization of the diagonal circle matrices, as a homomorphism. -/
def circleTorusHom : (ι × Fin n → Circle) →* productUnitaryGroup ι n p where
  toFun z := ⟨circleUnit ι n z, circleUnit_mem ι n p z⟩
  map_one' := Subtype.ext (Units.ext (circleMatrices_one ι n))
  map_mul' z w := Subtype.ext (Units.ext (circleMatrices_mul ι n z w))

omit [Fintype ι] [DecidableEq ι] in
theorem unitaryMatrices_circleTorusHom (z : ι × Fin n → Circle) :
    unitaryMatrices ι n p (circleTorusHom ι n p z) = circleMatrices ι n z := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_circleMatrices : Continuous (circleMatrices ι n) := by
  refine continuous_pi fun i => ?_
  refine Continuous.matrix_diagonal (continuous_pi fun k => ?_)
  exact continuous_subtype_val.comp (continuous_apply (i, k))

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_circleTorusHom : Continuous (circleTorusHom ι n p) := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.continuous_iff]
  refine ⟨continuous_circleMatrices ι n, ?_⟩
  exact (continuous_circleMatrices ι n).comp continuous_inv

omit [Fintype ι] [DecidableEq ι] in
theorem torusPoint_eq_circleTorusHom (θ : TorusAngles ι n) :
    torusPoint ι n p θ = circleTorusHom ι n p fun r => Circle.exp (θ r) := by
  apply Subtype.ext
  apply Units.ext
  funext i
  simp only [torusPoint, angleUnit, circleTorusHom, circleUnit, MonoidHom.coe_mk,
    OneHom.coe_mk, angleMatrices, circleMatrices, Circle.coe_exp, circlePoint]

end CircleTorus

section Centralizer

variable (p : ι → ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_pointCentralizer_iff (δ g : productUnitaryGroup ι n p) :
    g ∈ pointCentralizer ι n p δ ↔
      unitaryMatrices ι n p δ * unitaryMatrices ι n p g =
        unitaryMatrices ι n p g * unitaryMatrices ι n p δ := by
  rw [pointCentralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' := congrArg (fun x : productUnitaryGroup ι n p => unitaryMatrices ι n p x) h
    simpa [unitaryMatrices] using h'.symm
  · intro h
    apply Subtype.ext
    apply Units.ext
    simpa [unitaryMatrices] using h.symm

omit [Fintype ι] [DecidableEq ι] in
/-- Diagonal circle matrices commute with every torus point. -/
theorem circleTorusHom_mem_pointCentralizer (θ : TorusAngles ι n) (z : ι × Fin n → Circle) :
    circleTorusHom ι n p z ∈ pointCentralizer ι n p (torusPoint ι n p θ) := by
  rw [mem_pointCentralizer_iff]
  change angleMatrices ι n θ * circleMatrices ι n z = circleMatrices ι n z * angleMatrices ι n θ
  funext i
  simp only [Pi.mul_apply, angleMatrices, circleMatrices, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  ring

omit [DecidableEq ι] in
/-- The centralizer of a regular torus point is the group of diagonal circle matrices. -/
theorem mem_pointCentralizer_torusPoint_iff {θ : TorusAngles ι n}
    (hθ : vandermonde ι n θ ≠ 0) (g : productUnitaryGroup ι n p) :
    g ∈ pointCentralizer ι n p (torusPoint ι n p θ) ↔
      g ∈ (circleTorusHom ι n p).range := by
  rw [mem_pointCentralizer_iff]
  change angleMatrices ι n θ * unitaryMatrices ι n p g =
    unitaryMatrices ι n p g * angleMatrices ι n θ ↔ _
  constructor
  · intro h
    set X := unitaryMatrices ι n p g with hX
    have hoff : ∀ i a b, a ≠ b → X i a b = 0 := fun i a b hab =>
      apply_eq_zero_of_commute_angleMatrices hθ h i hab
    have hunit : X * productUnitaryInvolution ι n p X = 1 :=
      (AlgebraInvolution.mem_unitary_iff _ _).mp g.2
    have hnorm : ∀ r : ι × Fin n, ‖X r.1 r.2 r.2‖ = 1 := by
      intro r
      have h1 := congrFun (congrFun (congrFun hunit r.1) r.2) r.2
      rw [Pi.mul_apply, Matrix.mul_apply, Finset.sum_eq_single r.2] at h1
      · rw [productUnitaryInvolution_apply_diag, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq] at h1
        simp only [Pi.one_apply, Matrix.one_apply_eq] at h1
        have h2 : ‖X r.1 r.2 r.2‖ ^ 2 = 1 := by exact_mod_cast h1
        nlinarith [norm_nonneg (X r.1 r.2 r.2)]
      · intro k _ hk
        rw [hoff r.1 r.2 k (Ne.symm hk), zero_mul]
      · simp
    refine ⟨fun r => ⟨X r.1 r.2 r.2, by simpa [Submonoid.unitSphere] using hnorm r⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change unitaryMatrices ι n p (circleTorusHom ι n p _) = unitaryMatrices ι n p g
    refine (unitaryMatrices_circleTorusHom ι n p _).trans (Eq.trans ?_ hX)
    funext i
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [circleMatrices]
    · simp [circleMatrices, hab, hoff i a b hab]
  · rintro ⟨z, rfl⟩
    exact (mem_pointCentralizer_iff p _ _).1 (circleTorusHom_mem_pointCentralizer p θ z)

end Centralizer


section TorusLie

variable (ι n)

/-- The diagonal matrices `diag(i φ(i,1), …, i φ(i,n))`, as a real-linear map of the angles. -/
def torusAngleMap : TorusAngles ι n →ₗ[ℝ] ProductMatrices ι n where
  toFun φ := fun i => Matrix.diagonal fun k => (φ (i, k) : ℂ) * Complex.I
  map_add' φ ψ := by
    funext i
    simp only [Pi.add_apply, Matrix.diagonal_add]
    congr 1
    funext k
    push_cast
    ring
  map_smul' t φ := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, ← Matrix.diagonal_smul]
    congr 1
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem torusAngleMap_apply (φ : TorusAngles ι n) (i : ι) :
    torusAngleMap ι n φ i = Matrix.diagonal fun k => (φ (i, k) : ℂ) * Complex.I := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem torusAngleMap_injective : Function.Injective (torusAngleMap ι n) := by
  intro φ ψ h
  funext r
  have h1 := congrFun (congrFun (congrFun h r.1) r.2) r.2
  simp only [torusAngleMap_apply, Matrix.diagonal_apply_eq] at h1
  have h2 := congrArg Complex.im h1
  simpa using h2

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
theorem exp_productMatrices_apply (X : ProductMatrices ι n) (i : ι) :
    NormedSpace.exp X i = NormedSpace.exp (X i) :=
  open scoped Matrix.Norms.Operator in Pi.coe_exp X i

omit [DecidableEq ι] in
/-- The exponential of an imaginary diagonal matrix. -/
theorem exp_torusAngleMap (φ : TorusAngles ι n) :
    NormedSpace.exp (torusAngleMap ι n φ) = angleMatrices ι n φ := by
  funext i
  rw [exp_productMatrices_apply, torusAngleMap_apply, Matrix.exp_diagonal]
  congr 1
  funext k
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rfl

variable (p : ι → ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem torusAngleMap_mem_centralizerLie (θ φ : TorusAngles ι n) :
    torusAngleMap ι n φ ∈ centralizerLie ι n p (angleMatrices ι n θ) := by
  refine ⟨?_, ?_⟩
  · change torusAngleMap ι n φ + productUnitaryInvolution ι n p (torusAngleMap ι n φ) = 0
    funext i
    ext a b
    simp only [Pi.add_apply, Matrix.add_apply, Pi.zero_apply, Matrix.zero_apply]
    by_cases hab : a = b
    · subst hab
      rw [productUnitaryInvolution_apply_diag]
      simp only [torusAngleMap_apply, Matrix.diagonal_apply_eq, star_mul', Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · rw [productUnitaryInvolution_apply_of_ne p (by simp [torusAngleMap_apply, Ne.symm hab])]
      simp [torusAngleMap_apply, hab]
  · simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    funext i
    simp only [Pi.mul_apply, angleMatrices, torusAngleMap_apply, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    ring

omit [DecidableEq ι] in
/-- At regular angles, the Lie algebra of the centralizer consists of the imaginary diagonal
matrices. -/
theorem mem_centralizerLie_angleMatrices_iff {θ : TorusAngles ι n}
    (hθ : vandermonde ι n θ ≠ 0) (X : ProductMatrices ι n) :
    X ∈ centralizerLie ι n p (angleMatrices ι n θ) ↔ X ∈ LinearMap.range (torusAngleMap ι n) := by
  constructor
  · rintro ⟨hX1, hX2⟩
    change X + productUnitaryInvolution ι n p X = 0 at hX1
    simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq] at hX2
    have hcomm := hX2
    have hoff : ∀ i a b, a ≠ b → X i a b = 0 := fun i a b hab =>
      apply_eq_zero_of_commute_angleMatrices hθ hcomm i hab
    refine ⟨fun r => (X r.1 r.2 r.2).im, ?_⟩
    funext i
    ext a b
    by_cases hab : a = b
    · subst hab
      have h1 := congrFun (congrFun (congrFun hX1 i) a) a
      simp only [Pi.add_apply, Matrix.add_apply, Pi.zero_apply, Matrix.zero_apply] at h1
      rw [productUnitaryInvolution_apply_diag] at h1
      have hre : (X i a a).re = 0 := by
        have h2 := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h2
        linarith
      rw [torusAngleMap_apply, Matrix.diagonal_apply_eq]
      apply Complex.ext <;> simp [hre]
    · rw [torusAngleMap_apply, Matrix.diagonal_apply_ne _ hab, hoff i a b hab]
  · rintro ⟨φ, rfl⟩
    exact torusAngleMap_mem_centralizerLie ι n p θ φ

omit [DecidableEq ι] in
/-- The trace form on imaginary diagonal matrices is minus the standard inner product. -/
theorem sum_trace_torusAngleMap (φ ψ : TorusAngles ι n) :
    ∑ τ : ι, (Matrix.trace (torusAngleMap ι n φ τ * torusAngleMap ι n ψ τ)).re =
      -∑ r : ι × Fin n, φ r * ψ r := by
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [torusAngleMap_apply, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

end TorusLie


section Basis

variable (ι n) (p : ι → ℕ) {θ : TorusAngles ι n}

/-- At regular angles, the angle coordinates of the Lie algebra of the centralizer. -/
def torusAngleEquiv (hθ : vandermonde ι n θ ≠ 0) :
    TorusAngles ι n ≃ₗ[ℝ] centralizerLie ι n p (angleMatrices ι n θ) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (torusAngleMap ι n) (torusAngleMap_mem_centralizerLie ι n p θ))
    ⟨fun φ ψ h => torusAngleMap_injective ι n (congrArg Subtype.val h), fun X => by
      obtain ⟨φ, hφ⟩ := (mem_centralizerLie_angleMatrices_iff ι n p hθ X).1 X.2
      exact ⟨φ, Subtype.ext hφ⟩⟩

omit [DecidableEq ι] in
theorem coe_torusAngleEquiv (hθ : vandermonde ι n θ ≠ 0) (φ : TorusAngles ι n) :
    (torusAngleEquiv ι n p hθ φ : ProductMatrices ι n) = torusAngleMap ι n φ := rfl

omit [DecidableEq ι] in
theorem finrank_centralizerLie_angleMatrices (hθ : vandermonde ι n θ ≠ 0) :
    Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)) = Fintype.card ι * n := by
  rw [← (torusAngleEquiv ι n p hθ).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin]

/-- The enumeration of the angle coordinates by `Fin` of the dimension. -/
def torusAngleIndex (hθ : vandermonde ι n θ ≠ 0) :
    ι × Fin n ≃ Fin (Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ))) :=
  Fintype.equivFinOfCardEq (by
    rw [finrank_centralizerLie_angleMatrices ι n p hθ, Fintype.card_prod, Fintype.card_fin])

/-- The basis of the Lie algebra of the centralizer given by the angle coordinates. -/
def torusAngleBasis (hθ : vandermonde ι n θ ≠ 0) :
    Module.Basis (Fin (Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)))) ℝ
      (centralizerLie ι n p (angleMatrices ι n θ)) :=
  ((Pi.basisFun ℝ (ι × Fin n)).map (torusAngleEquiv ι n p hθ)).reindex
    (torusAngleIndex ι n p hθ)

omit [DecidableEq ι] in
theorem torusAngleBasis_repr (hθ : vandermonde ι n θ ≠ 0)
    (X : centralizerLie ι n p (angleMatrices ι n θ)) (j) :
    (torusAngleBasis ι n p hθ).repr X j =
      (torusAngleEquiv ι n p hθ).symm X ((torusAngleIndex ι n p hθ).symm j) := by
  simp [torusAngleBasis]

theorem torusAngleBasis_apply (hθ : vandermonde ι n θ ≠ 0) (j) :
    ((torusAngleBasis ι n p hθ j : centralizerLie ι n p (angleMatrices ι n θ)) :
      ProductMatrices ι n) =
      torusAngleMap ι n (Pi.single ((torusAngleIndex ι n p hθ).symm j) 1) := by
  simp [torusAngleBasis, coe_torusAngleEquiv]

/-- The trace-form Gram determinant of the angle basis has absolute value `1`. -/
theorem abs_det_trace_torusAngleBasis (hθ : vandermonde ι n θ ≠ 0) :
    |(Matrix.of fun i j => ∑ τ : ι, (Matrix.trace
      (((torusAngleBasis ι n p hθ i : centralizerLie ι n p (angleMatrices ι n θ)) :
        ProductMatrices ι n) τ *
      ((torusAngleBasis ι n p hθ j : centralizerLie ι n p (angleMatrices ι n θ)) :
        ProductMatrices ι n) τ)).re).det| = 1 := by
  have h : (Matrix.of fun i j => ∑ τ : ι, (Matrix.trace
      (((torusAngleBasis ι n p hθ i : centralizerLie ι n p (angleMatrices ι n θ)) :
        ProductMatrices ι n) τ *
      ((torusAngleBasis ι n p hθ j : centralizerLie ι n p (angleMatrices ι n θ)) :
        ProductMatrices ι n) τ)).re) = -1 := by
    ext i j
    rw [Matrix.of_apply, torusAngleBasis_apply, torusAngleBasis_apply, sum_trace_torusAngleMap,
      Matrix.neg_apply, neg_inj]
    set σ := torusAngleIndex ι n p hθ
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Finset.sum_eq_single (σ.symm i)]
      · simp
      · intro r _ hr
        simp [hr]
      · simp
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r = σ.symm i
      · subst hr
        have : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
        simp [Ne.symm this]
      · simp [hr]
  rw [h, Matrix.det_neg, Matrix.det_one, mul_one]
  simp

end Basis


section Mass

open scoped Real

/-- `2π > 0`, for the standard measure on `AddCircle (2π)`. -/
local instance torusMassTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

omit [Fintype ι] [DecidableEq ι] in
theorem angleMatrices_eq_circleMatrices (θ : TorusAngles ι n) :
    angleMatrices ι n θ = circleMatrices ι n fun r => Circle.exp (θ r) := by
  funext i
  simp only [angleMatrices, circleMatrices, Circle.coe_exp, circlePoint]

omit [Fintype ι] [DecidableEq ι] in
theorem circleMatrices_injective : Function.Injective (circleMatrices ι n) := by
  intro z w h
  funext r
  have h1 := congrFun (congrFun (congrFun h r.1) r.2) r.2
  simp only [circleMatrices, Matrix.diagonal_apply_eq] at h1
  exact Circle.ext h1

/-- In `AddCircle (2π)`, the open ball of radius `ε ≤ π` about `0` is the image of
`(-ε, ε)`. -/
theorem addCircle_norm_lt_iff {ε : ℝ} (hε : ε ≤ π) (y : AddCircle (2 * π)) :
    ‖y‖ < ε ↔ ∃ t : ℝ, |t| < ε ∧ (t : AddCircle (2 * π)) = y := by
  constructor
  · intro hy
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨s - round ((2 * π)⁻¹ * s) * (2 * π), ?_, ?_⟩
    · rwa [← AddCircle.norm_eq]
    · rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      exact ⟨-round ((2 * π)⁻¹ * s), by rw [zsmul_eq_mul]; push_cast; ring⟩
  · rintro ⟨t, ht, rfl⟩
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * π) Real.two_pi_pos.ne').2
      (by rw [abs_of_pos Real.two_pi_pos]; linarith)]
    exact ht

variable (ι n) (p : ι → ℕ)

/-- The circle coordinates `x ↦ diag(e^{i x})` of the centralizer of a torus point. -/
def torusCoordinates (θ : TorusAngles ι n) (x : ι × Fin n → AddCircle (2 * π)) :
    pointCentralizer ι n p (torusPoint ι n p θ) :=
  ⟨circleTorusHom ι n p fun r => AddCircle.toCircle (x r),
    circleTorusHom_mem_pointCentralizer p θ _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem unitaryMatrices_torusCoordinates (θ : TorusAngles ι n)
    (x : ι × Fin n → AddCircle (2 * π)) :
    unitaryMatrices ι n p (torusCoordinates ι n p θ x).1 =
      circleMatrices ι n fun r => AddCircle.toCircle (x r) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem torusCoordinates_add (θ : TorusAngles ι n) (x y : ι × Fin n → AddCircle (2 * π)) :
    torusCoordinates ι n p θ (x + y) = torusCoordinates ι n p θ x * torusCoordinates ι n p θ y := by
  apply Subtype.ext
  change circleTorusHom ι n p _ = circleTorusHom ι n p _ * circleTorusHom ι n p _
  rw [← map_mul]
  congr 1
  funext r
  exact AddCircle.toCircle_add (x r) (y r)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_torusCoordinates (θ : TorusAngles ι n) :
    Continuous (torusCoordinates ι n p θ) :=
  Continuous.subtype_mk ((continuous_circleTorusHom ι n p).comp
    (continuous_pi fun r => AddCircle.continuous_toCircle.comp (continuous_apply r))) _

omit [Fintype ι] [DecidableEq ι] in
theorem torusCoordinates_injective (θ : TorusAngles ι n) :
    Function.Injective (torusCoordinates ι n p θ) := by
  intro x y h
  have h0 := congrArg (fun g : pointCentralizer ι n p (torusPoint ι n p θ) =>
      unitaryMatrices ι n p g.1) h
  simp only [unitaryMatrices_torusCoordinates] at h0
  have h1 := circleMatrices_injective h0
  funext r
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (congrFun h1 r)

omit [DecidableEq ι] in
theorem torusCoordinates_surjective {θ : TorusAngles ι n} (hθ : vandermonde ι n θ ≠ 0) :
    Function.Surjective (torusCoordinates ι n p θ) := by
  intro g
  obtain ⟨z, hz⟩ := (mem_pointCentralizer_torusPoint_iff p hθ g.1).1 g.2
  choose t ht using fun r => Circle.exp_surjective (z r)
  refine ⟨fun r => (t r : AddCircle (2 * π)), Subtype.ext ?_⟩
  rw [← hz]
  change circleTorusHom ι n p _ = circleTorusHom ι n p _
  congr 1
  funext r
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, ht]

/-- At regular angles, the circle coordinates are a homeomorphism onto the centralizer. -/
def torusCoordinatesHomeomorph {θ : TorusAngles ι n} (hθ : vandermonde ι n θ ≠ 0) :
    (ι × Fin n → AddCircle (2 * π)) ≃ₜ pointCentralizer ι n p (torusPoint ι n p θ) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨torusCoordinates_injective ι n p θ, torusCoordinates_surjective ι n p hθ⟩)
    (continuous_torusCoordinates ι n p θ)


omit [DecidableEq ι] in
/-- The circle coordinates of the exponential image of a coordinate box of side `2ε ≤ 2π`
form the product of the balls of radius `ε`. -/
theorem torusCoordinates_preimage {θ : TorusAngles ι n} (hθ : vandermonde ι n θ ≠ 0)
    {ε : ℝ} (hε : ε ≤ π) :
    torusCoordinates ι n p θ ⁻¹'
      ((fun h : pointCentralizer ι n p (torusPoint ι n p θ) => unitaryMatrices ι n p h.1) ⁻¹'
        ((fun X : centralizerLie ι n p (angleMatrices ι n θ) =>
          NormedSpace.exp (X : ProductMatrices ι n)) ''
          {X | ∀ i, |(torusAngleBasis ι n p hθ).repr X i| < ε})) =
      Set.pi Set.univ fun _ => Metric.ball 0 ε := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    true_implies, mem_ball_zero_iff, unitaryMatrices_torusCoordinates]
  constructor
  · rintro ⟨X, hX, hexp⟩ r
    obtain ⟨φ, rfl⟩ := (torusAngleEquiv ι n p hθ).surjective X
    rw [coe_torusAngleEquiv, exp_torusAngleMap, angleMatrices_eq_circleMatrices] at hexp
    have h1 := congrFun (circleMatrices_injective hexp) r
    rw [addCircle_norm_lt_iff hε]
    refine ⟨φ r, ?_, ?_⟩
    · have := hX (torusAngleIndex ι n p hθ r)
      rwa [torusAngleBasis_repr, LinearEquiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    · apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
      rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, h1]
  · intro hx
    choose t ht hxt using fun r => (addCircle_norm_lt_iff hε (x r)).1 (hx r)
    refine ⟨torusAngleEquiv ι n p hθ t, fun i => ?_, ?_⟩
    · rw [torusAngleBasis_repr, LinearEquiv.symm_apply_apply]
      exact ht _
    · rw [coe_torusAngleEquiv, exp_torusAngleMap, angleMatrices_eq_circleMatrices]
      congr 1
      funext r
      rw [← hxt r, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]

omit [DecidableEq ι] in
theorem volume_pi_ball_addCircle {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π) :
    volume (Set.pi Set.univ fun _ : ι × Fin n => Metric.ball (0 : AddCircle (2 * π)) ε) =
      ENNReal.ofReal ((2 * ε) ^ (Fintype.card ι * n)) := by
  have hb : volume (Metric.ball (0 : AddCircle (2 * π)) ε) = ENNReal.ofReal (2 * ε) := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      min_eq_right (by linarith)]
  rw [volume_pi_pi]
  simp only [hb, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]

omit [DecidableEq ι] in
theorem volume_univ_addCircle_pi :
    volume (Set.univ : Set (ι × Fin n → AddCircle (2 * π))) =
      ENNReal.ofReal ((2 * π) ^ (Fintype.card ι * n)) := by
  rw [← Set.pi_univ, volume_pi_pi]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow Real.two_pi_pos.le]

/-- At a regular torus point, the trace density `c` of a Haar measure on the centralizer is
positive, and the measure has total mass `c (2π)^{|ι| n}`. -/
theorem OrbitMeasures.pos_and_centralizer_univ_torusPoint
    {μG : Measure (productUnitaryGroup ι n p)} {θ : TorusAngles ι n} {c : ℝ}
    (hθ : vandermonde ι n θ ≠ 0) (M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c) :
    0 < c ∧ M.centralizer Set.univ = ENNReal.ofReal (c * (2 * π) ^ (Fintype.card ι * n)) := by
  set K := pointCentralizer ι n p (torusPoint ι n p θ)
  set N := Fintype.card ι * n
  let e := torusCoordinatesHomeomorph ι n p hθ
  have : CompactSpace K := e.compactSpace
  have : SecondCountableTopology K := e.symm.secondCountableTopology
  have := M.haar
  let me := e.toMeasurableEquiv
  let ν : Measure K := Measure.map me volume
  have hνapply : ∀ A, ν A = volume (torusCoordinates ι n p θ ⁻¹' A) := fun A => me.map_apply A
  have : IsFiniteMeasure ν := ⟨by rw [hνapply]; exact measure_lt_top _ _⟩
  have : IsMulLeftInvariant ν := by
    constructor
    intro g
    obtain ⟨y, rfl⟩ := e.surjective g
    ext A hA
    rw [Measure.map_apply (measurable_const_mul _) hA, hνapply, hνapply]
    have : torusCoordinates ι n p θ ⁻¹' ((fun h => e y * h) ⁻¹' A) =
        (fun x => y + x) ⁻¹' (torusCoordinates ι n p θ ⁻¹' A) := by
      ext x
      simp only [Set.mem_preimage]
      rw [torusCoordinates_add]
      rfl
    rw [this, measure_preimage_add]
  have hscal := isMulLeftInvariant_eq_smul ν M.centralizer
  set s := haarScalarFactor ν M.centralizer
  have hνs : ∀ A, ν A = s * M.centralizer A := fun A => by
    conv_lhs => rw [hscal]
    exact Measure.nnreal_smul_coe_apply _ _ _
  have hνuniv : ν Set.univ = ENNReal.ofReal ((2 * π) ^ N) := by
    rw [hνapply, Set.preimage_univ, volume_univ_addCircle_pi ι n]
  have hs0 : s ≠ 0 := by
    intro h0
    have h := hνs Set.univ
    rw [hνuniv, h0, ENNReal.coe_zero, zero_mul, ENNReal.ofReal_eq_zero] at h
    exact absurd h (not_le.2 (pow_pos Real.two_pi_pos _))
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
  have htoReal : ∀ A, (ν A).toReal = s * (M.centralizer A).toReal := fun A => by
    rw [hνs, ENNReal.toReal_mul, ENNReal.coe_toReal]
  -- the boxes of the trace density
  let S : ℝ → Set K := fun ε =>
    (fun h : K => unitaryMatrices ι n p h.1) ⁻¹'
      ((fun X : centralizerLie ι n p (angleMatrices ι n θ) =>
        NormedSpace.exp (X : ProductMatrices ι n)) ''
        {X | ∀ i, |(torusAngleBasis ι n p hθ).repr X i| < ε})
  have hS : ∀ ε, 0 < ε → ε ≤ π → (M.centralizer (S ε)).toReal /
      (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)) = (s : ℝ)⁻¹ := by
    intro ε hε hεπ
    rw [show (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)) =
      (2 * ε) ^ N by rw [finrank_centralizerLie_angleMatrices ι n p hθ]]
    have h := htoReal (S ε)
    rw [hνapply, torusCoordinates_preimage ι n p hθ hεπ, volume_pi_ball_addCircle ι n hε hεπ,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)] at h
    have h2 : (0 : ℝ) < (2 * ε) ^ N := pow_pos (by linarith) _
    rw [div_eq_iff h2.ne', h]
    field_simp
  have hd : Tendsto (fun ε : ℝ => (M.centralizer (S ε)).toReal /
      (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)))
      (𝓝[>] 0) (𝓝 c) := by
    have h := M.density (torusAngleBasis ι n p hθ)
    erw [abs_det_trace_torusAngleBasis ι n p hθ, Real.sqrt_one, mul_one] at h
    exact h
  have hlim : Tendsto (fun ε : ℝ => (M.centralizer (S ε)).toReal /
      (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)))
      (𝓝[>] 0) (𝓝 (s : ℝ)⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact (hS ε hε.1 hε.2.le).symm
  have hc : c = (s : ℝ)⁻¹ := tendsto_nhds_unique hd hlim
  have hfin : M.centralizer Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top).ne
  refine ⟨hc ▸ inv_pos.2 hspos, ?_⟩
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  have h := htoReal Set.univ
  rw [hνuniv, ENNReal.toReal_ofReal (pow_nonneg Real.two_pi_pos.le _)] at h
  have h3 : (M.centralizer Set.univ).toReal = (s : ℝ)⁻¹ * (2 * π) ^ N := by
    rw [h]
    field_simp
  rw [h3, ← hc]

/-- At a regular torus point, the trace density of the orbit measures is positive. -/
theorem OrbitMeasures.density_pos_of_torusPoint {μG : Measure (productUnitaryGroup ι n p)}
    {θ : TorusAngles ι n} {c : ℝ} (hθ : vandermonde ι n θ ≠ 0)
    (M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c) : 0 < c :=
  (M.pos_and_centralizer_univ_torusPoint ι n p hθ).1

/-- At a regular torus point, a Haar measure of trace density `c` on the centralizer has total
mass `c (2π)^{|ι| n}`. -/
theorem OrbitMeasures.centralizer_univ_torusPoint {μG : Measure (productUnitaryGroup ι n p)}
    {θ : TorusAngles ι n} {c : ℝ} (hθ : vandermonde ι n θ ≠ 0)
    (M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c) :
    M.centralizer Set.univ = ENNReal.ofReal (c * (2 * π) ^ (Fintype.card ι * n)) :=
  (M.pos_and_centralizer_univ_torusPoint ι n p hθ).2

/-- The real form of `OrbitMeasures.centralizer_univ_torusPoint`. -/
theorem OrbitMeasures.toReal_centralizer_univ_torusPoint
    {μG : Measure (productUnitaryGroup ι n p)} {θ : TorusAngles ι n} {c : ℝ}
    (hθ : vandermonde ι n θ ≠ 0) (M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c) :
    (M.centralizer Set.univ).toReal = c * (2 * π) ^ (Fintype.card ι * n) := by
  rw [M.centralizer_univ_torusPoint ι n p hθ, ENNReal.toReal_ofReal]
  exact mul_nonneg (M.density_pos_of_torusPoint ι n p hθ).le
    (pow_nonneg Real.two_pi_pos.le _)

end Mass

end

end Langlands.RealReductive
