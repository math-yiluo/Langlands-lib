import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure
import Langlands.Representation.Plancherel.RationalUnramifiedLocalDivisibilityProof

/-!
# Slices of the centralizer of a regular point

Let `ι` be a finite index type, let `G = productUnitaryGroup ι n p` and let `γ₀ ∈ G` be regular.
This file constructs an open neighbourhood `U` of `γ₀` in its centralizer `H` and a neighbourhood
`N` of the characteristic polynomial coefficients of `γ₀` such that

* every point of `U` is regular,
* two points of `U` with the same characteristic polynomials are equal, and
* every point of `G` whose characteristic polynomial coefficients lie in `N` is stably conjugate
  (conjugate in `∏_i GL_n(ℂ)`) to a point of `U`.

The proof diagonalizes `γ₀ = P Λ P⁻¹`. The points of `H` are the `P d P⁻¹` with `d` diagonal, and
`P d P⁻¹` lies in `G` exactly when `σ(d) Q d = Q` for `Q = σ(P) P`. The eigenvalues of a point `g`
of `G` near `γ₀` are followed near those of `γ₀`; since they are stable under
`z ↦ conj(z)⁻¹`, they satisfy the same relation as the eigenvalues of `γ₀`.
-/

namespace Langlands.RealReductive

open Polynomial _root_.Topology Filter Langlands.Shimura Matrix

noncomputable section

section Matrices

variable {n : ℕ}

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem eq_diagonal_of_commute_diagonal {d : Fin n → ℂ} (hd : Function.Injective d)
    {X : Matrix (Fin n) (Fin n) ℂ} (h : Commute X (Matrix.diagonal d)) :
    X = Matrix.diagonal fun k => X k k := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp
  · have h1 := congrFun (congrFun h.eq a) b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    rw [Matrix.diagonal_apply_ne _ hab]
    have h2 : X a b * (d b - d a) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 fun h => hab (hd h).symm)

/-- **Diagonalization.** A matrix with `n` distinct eigenvalues `r k` is conjugate to the
diagonal matrix with entries `r k`. -/
theorem exists_mul_eq_mul_diagonal {M : Matrix (Fin n) (Fin n) ℂ} {r : Fin n → ℂ}
    (hr : Function.Injective r) (hroot : ∀ k, M.charpoly.IsRoot (r k)) :
    ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ, M * P = P * Matrix.diagonal r := by
  have hev : ∀ k, ∃ v, Module.End.HasEigenvector (Matrix.toLin' M) (r k) v := fun k =>
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
      rw [Matrix.charpoly_toLin']
      exact hroot k)).exists_hasEigenvector
  choose v hv using hev
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) r hr v hv
  set P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a k => v k a with hP
  have hunit : IsUnit P := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    convert hli using 1
    funext k a
    rfl
  refine ⟨hunit.unit, ?_⟩
  ext a k
  rw [IsUnit.unit_spec, Matrix.mul_diagonal]
  have h1 := congrFun (hv k).apply_eq_smul a
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul] at h1
  simp only [Matrix.mul_apply, hP, Matrix.of_apply]
  rw [h1, mul_comm]

/-- The characteristic polynomial of a conjugate of a diagonal matrix. -/
theorem charpoly_conj_diagonal (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ) :
    ((P : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ)).charpoly = ∏ k, (X - C (d k)) := by
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

/-- The roots of `∏_k (X - d_k)`. -/
theorem roots_prod_X_sub_C_fin (d : Fin n → ℂ) :
    (∏ k, (X - C (d k))).roots = Finset.univ.val.map d := by
  have h : (Finset.univ.val.map fun k => X - C (d k)) =
      (Finset.univ.val.map d).map fun a => X - C a := by
    rw [Multiset.map_map]
    rfl
  rw [Finset.prod_eq_multiset_prod, h, Polynomial.roots_multiset_prod_X_sub_C]

/-- The value of a characteristic polynomial through its coefficients below the leading one. -/
theorem eval_charpoly_eq_sum (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    M.charpoly.eval t = t ^ n + ∑ m : Fin n, M.charpoly.coeff m * t ^ (m : ℕ) := by
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  conv_lhs => rw [(Matrix.charpoly_monic M).as_sum]
  rw [hdeg, eval_add, eval_pow, eval_X, eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- A root of the characteristic polynomial of an invertible matrix is nonzero. -/
theorem ne_zero_of_isRoot_charpoly {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) {z : ℂ}
    (hz : M.charpoly.IsRoot z) : z ≠ 0 := by
  rintro rfl
  have h0 : M.charpoly.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hz
  have hdet := Matrix.det_eq_sign_charpoly_coeff M
  rw [h0, mul_zero] at hdet
  exact ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero hdet

/-- The roots of the characteristic polynomial of a matrix that is conjugate to the diagonal
matrix with entries `r k`. -/
theorem roots_charpoly_of_mul_eq_mul_diagonal {M : Matrix (Fin n) (Fin n) ℂ}
    {P : (Matrix (Fin n) (Fin n) ℂ)ˣ} {r : Fin n → ℂ} (h : M * P = P * Matrix.diagonal r) :
    M.charpoly.roots = Finset.univ.val.map r := by
  have hM : M = (P : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal r *
      ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [hM, charpoly_conj_diagonal, roots_prod_X_sub_C_fin]

end Matrices

section Involution

variable {A : Type*} [Ring A] [Algebra ℝ A] (σ : AlgebraInvolution ℝ A)

/-- **Unitary conjugates of a unit.** For units `P` and `d`, the conjugate `P d P⁻¹` is unitary
exactly when `σ(d) Q d = Q` for `Q = σ(P) P`. -/
theorem conj_mem_unitary_iff_frame (P d : Aˣ) :
    P * d * P⁻¹ ∈ σ.unitary ↔ σ.units d * (σ.units P * P) * d = σ.units P * P := by
  have hmem : ∀ x : Aˣ, x ∈ σ.unitary ↔ x * σ.units x = 1 := fun x => by
    rw [σ.mem_unitary_iff, Units.ext_iff]
    rfl
  have key : σ.units (P * d * P⁻¹) = (σ.units P)⁻¹ * σ.units d * σ.units P := by
    simp only [AlgebraInvolution.units_mul, AlgebraInvolution.units_inv]
    group
  rw [hmem, key]
  set s := σ.units P
  set t := σ.units d
  constructor
  · intro h
    calc t * (s * P) * d = s * P * d⁻¹ * P⁻¹ * (P * d * P⁻¹ * (s⁻¹ * t * s)) * P * d := by
          group
      _ = s * P := by rw [h]; group
  · intro h
    calc P * d * P⁻¹ * (s⁻¹ * t * s) = P * d * P⁻¹ * s⁻¹ * (t * (s * P) * d) * d⁻¹ * P⁻¹ := by
          group
      _ = 1 := by rw [h]; group

end Involution

section Frame

variable {ι : Type*} {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "σ" => productUnitaryInvolution ι n p

/-- The factor at `i` of a unit of `∏_i M_n(ℂ)`, as a unit of `M_n(ℂ)`. -/
def unitFactor (P : Aˣ) (i : ι) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  Units.map (Pi.evalMonoidHom (fun _ : ι => Matrix (Fin n) (Fin n) ℂ) i) P

@[simp] theorem unitFactor_val (P : Aˣ) (i : ι) :
    ((unitFactor P i : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = (P : A) i := rfl

@[simp] theorem unitFactor_inv_val (P : Aˣ) (i : ι) :
    (((unitFactor P i)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      ((P⁻¹ : Aˣ) : A) i := rfl

/-- The unit of `∏_i M_n(ℂ)` with factors `P i`. -/
def unitOfFactors (P : ι → (Matrix (Fin n) (Fin n) ℂ)ˣ) : Aˣ where
  val i := P i
  inv i := ((P i)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  val_inv := by funext i; exact (P i).mul_inv
  inv_val := by funext i; exact (P i).inv_mul

/-- The diagonal matrices with entries `ν i k`. -/
def diagonalMatrices (ν : ι → Fin n → ℂ) : A := fun i => Matrix.diagonal (ν i)

/-- The diagonal unit with nonzero entries `ν i k`. -/
def diagonalUnit (ν : ι → Fin n → ℂ) (hν : ∀ i k, ν i k ≠ 0) : Aˣ where
  val := diagonalMatrices ν
  inv := diagonalMatrices fun i k => (ν i k)⁻¹
  val_inv := by
    funext i
    simp only [diagonalMatrices, Pi.mul_apply, Matrix.diagonal_mul_diagonal, Pi.one_apply]
    rw [← Matrix.diagonal_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hν i k)
  inv_val := by
    funext i
    simp only [diagonalMatrices, Pi.mul_apply, Matrix.diagonal_mul_diagonal, Pi.one_apply]
    rw [← Matrix.diagonal_one]
    congr 1
    funext k
    exact inv_mul_cancel₀ (hν i k)

theorem involution_diagonalMatrices (ν : ι → Fin n → ℂ) :
    σ (diagonalMatrices ν) = diagonalMatrices fun i k => star (ν i k) := by
  funext i
  exact signatureAdjoint_diagonal n (p i) (ν i)

theorem diagonalMatrices_mul_diagonalMatrices (ν μ : ι → Fin n → ℂ) :
    diagonalMatrices ν * diagonalMatrices μ = diagonalMatrices (ν * μ) := by
  funext i
  simp only [diagonalMatrices, Pi.mul_apply, Matrix.diagonal_mul_diagonal]
  rfl

/-- A diagonal frame of `γ₀`: distinct eigenvalues `λ i k` and a unit `P` with
`γ₀ P = P Λ`, where `Λ` is diagonal with entries `λ i k`. -/
theorem exists_frame {γ₀ : G} (hγ₀ : IsRegularPoint ι n p γ₀) :
    ∃ (l : ι → Fin n → ℂ) (P : Aˣ), (∀ i, Function.Injective (l i)) ∧
      (∀ i k, (unitaryMatrices ι n p γ₀ i).charpoly.IsRoot (l i k)) ∧
      unitaryMatrices ι n p γ₀ * P = P * diagonalMatrices l := by
  have hl : ∀ i, ∃ l : Fin n → ℂ, Function.Injective l ∧
      ∀ k, (unitaryMatrices ι n p γ₀ i).charpoly.IsRoot (l k) := by
    intro i
    set s := (unitaryMatrices ι n p γ₀ i).charpoly.roots.toFinset
    have hcard : s.card = n := by
      rw [Multiset.toFinset_card_of_nodup (hγ₀ i), IsAlgClosed.card_roots_eq_natDegree,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    let e : s ≃ Fin n := s.equivFinOfCardEq hcard
    refine ⟨fun k => (e.symm k : ℂ), fun k k' h => e.symm.injective (Subtype.ext h), fun k => ?_⟩
    have hmem := (e.symm k).2
    rw [Multiset.mem_toFinset] at hmem
    exact Polynomial.isRoot_of_mem_roots hmem
  choose l hinj hroot using hl
  have hP : ∀ i, ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      unitaryMatrices ι n p γ₀ i * P = P * Matrix.diagonal (l i) := fun i =>
    exists_mul_eq_mul_diagonal (hinj i) (hroot i)
  choose P hP using hP
  refine ⟨l, unitOfFactors P, hinj, hroot, ?_⟩
  funext i
  exact hP i

/-- The condition `σ(d) Q d = Q` of `conj_mem_unitary_iff_frame` for a diagonal unit `d`,
entry by entry. -/
theorem frame_condition_iff (P : Aˣ) (d : ι → Fin n → ℂ) (hd : ∀ i k, d i k ≠ 0) :
    (productUnitaryInvolution ι n p).units (diagonalUnit d hd) *
        ((productUnitaryInvolution ι n p).units P * P) * diagonalUnit d hd =
        (productUnitaryInvolution ι n p).units P * P ↔
      ∀ i a b, star (d i a) * (σ (P : A) * P) i a b * d i b = (σ (P : A) * P) i a b := by
  rw [Units.ext_iff]
  simp only [Units.val_mul, AlgebraInvolution.units_val]
  rw [show ((diagonalUnit d hd : Aˣ) : A) = diagonalMatrices d from rfl,
    involution_diagonalMatrices]
  constructor
  · intro h i a b
    have h1 := congrFun (congrFun (congrFun h i) a) b
    simpa only [diagonalMatrices, Pi.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] using h1
  · intro h
    funext i
    ext a b
    simpa only [diagonalMatrices, Pi.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      using h i a b

/-- The roots of the characteristic polynomial of a factor of a point of `G` are stable under
`z ↦ conj(z)⁻¹`. -/
theorem isRoot_charpoly_inv_star (g : G) (i : ι) {z : ℂ}
    (hz : (unitaryMatrices ι n p g i).charpoly.IsRoot z) :
    (unitaryMatrices ι n p g i).charpoly.IsRoot (star z)⁻¹ := by
  set M := unitaryMatrices ι n p g i with hM
  set J := signatureMatrix n (p i)
  have hJJ : J * J = 1 := signatureMatrix_sq n (p i)
  have hunit : M * (J * Mᴴ * J) = 1 := by
    have h := ((productUnitaryInvolution ι n p).mem_unitary_iff (g : Aˣ)).1 g.2
    exact congrFun h i
  have hMunit : IsUnit M := (unitFactor (g : Aˣ) i).isUnit
  have hz0 : z ≠ 0 := ne_zero_of_isRoot_charpoly hMunit hz
  set w := (star z)⁻¹
  have hscal : ∀ t : ℂ, Matrix.scalar (Fin n) t = t • (1 : Matrix (Fin n) (Fin n) ℂ) := fun t => by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have key : w • (1 : Matrix (Fin n) (Fin n) ℂ) - M = w • (M * J * (M - z • 1)ᴴ * J) := by
    have e1 : M * J * (M - z • 1)ᴴ * J = 1 - star z • M := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc M J J, hJJ, Matrix.mul_one]
      rw [show M * J * Mᴴ * J = M * (J * Mᴴ * J) by simp only [Matrix.mul_assoc], hunit]
    rw [e1, smul_sub, smul_smul, inv_mul_cancel₀ (star_ne_zero.2 hz0), one_smul]
  have hz' : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, hscal] at hz
    exact hz
  have hdet : (M - z • 1).det = 0 := by
    rw [← neg_sub, Matrix.det_neg, hz', mul_zero]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, hscal, key, Matrix.det_smul, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdet, star_zero]
  simp

end Frame

section Slice

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "σ" => productUnitaryInvolution ι n p

/-- **Slices of the centralizer of a regular point.** Let `ι` be finite. For a regular point `γ₀`
there is an open neighbourhood `U` of `γ₀` in its centralizer such that the points of `U` are
regular, two points of `U` with the same characteristic polynomials are equal, and, for some
neighbourhood `N` of the characteristic polynomial coefficients of `γ₀`, every point of `G` with
coefficients in `N` is stably conjugate to a point of `U`. -/
theorem exists_regularSlice {γ₀ : G} (hγ₀ : IsRegularPoint ι n p γ₀) :
    ∃ U : Set (pointCentralizer ι n p γ₀), IsOpen U ∧ (∃ u ∈ U, (u : G) = γ₀) ∧
      (∀ u ∈ U, IsRegularPoint ι n p u) ∧
      (∀ u ∈ U, ∀ u' ∈ U, (∀ i, (unitaryMatrices ι n p u i).charpoly =
        (unitaryMatrices ι n p u' i).charpoly) → u = u') ∧
      ∃ N ∈ 𝓝 (fun i (k : Fin n) => (unitaryMatrices ι n p γ₀ i).charpoly.coeff k),
        ∀ g : G, (fun i (k : Fin n) => (unitaryMatrices ι n p g i).charpoly.coeff k) ∈ N →
          ∃ v ∈ U, IsStablyConjugate ι n p v g := by
  obtain ⟨l, P, hl, hroot, hP⟩ := exists_frame hγ₀
  have hl0 : ∀ i k, l i k ≠ 0 := fun i k =>
    ne_zero_of_isRoot_charpoly (unitFactor (γ₀ : Aˣ) i).isUnit (hroot i k)
  set dl := diagonalUnit l hl0 with hdl
  have hγ : (γ₀ : Aˣ) = P * dl * P⁻¹ := by
    apply Units.ext
    change unitaryMatrices ι n p γ₀ = (P : A) * diagonalMatrices l * ((P⁻¹ : Aˣ) : A)
    rw [← hP, mul_assoc, Units.mul_inv, mul_one]
  have hΛ : ((P⁻¹ : Aˣ) : A) * unitaryMatrices ι n p γ₀ * P = diagonalMatrices l := by
    rw [mul_assoc, hP, ← mul_assoc, Units.inv_mul, one_mul]
  -- the relation satisfied by the eigenvalues of `γ₀`
  have hQl : ∀ i a b, (σ (P : A) * P) i a b ≠ 0 → star (l i a) * l i b = 1 := by
    have hmem : P * dl * P⁻¹ ∈ G := hγ ▸ γ₀.2
    have h := (frame_condition_iff (p := p) P l hl0).1 ((conj_mem_unitary_iff_frame σ P dl).1 hmem)
    intro i a b hab
    have h1 := h i a b
    have h2 : (star (l i a) * l i b) * (σ (P : A) * P) i a b = 1 * (σ (P : A) * P) i a b := by
      linear_combination h1
    exact mul_right_cancel₀ hab h2
  -- separation of the eigenvalues
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ i k k', ‖l i k - l i k'‖ < 3 * ε → k = k' := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ι × Fin n × Fin n, x.2.1 ≠ x.2.2 →
        3 * ε < ‖l x.1 x.2.1 - l x.1 x.2.2‖ := by
      rw [Filter.eventually_all]
      intro x
      by_cases hx : x.2.1 = x.2.2
      · exact Filter.Eventually.of_forall fun _ h => absurd hx h
      · have hpos : 0 < ‖l x.1 x.2.1 - l x.1 x.2.2‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun h => hx (hl x.1 h))
        have ht : Tendsto (fun ε : ℝ => 3 * ε) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun ε : ℝ => 3 * ε) (𝓝 0) (𝓝 (3 * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        filter_upwards [ht.eventually (gt_mem_nhds hpos)] with ε hε _ using hε
    obtain ⟨ε, hε1, hε2⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨ε, hε2, fun i k k' h => by_contra fun hne => ?_⟩
    have := hε1 (i, k, k') hne
    linarith
  have hclose : ∀ i k k' (z : ℂ), ‖z - l i k‖ < ε → ‖z - l i k'‖ < 2 * ε → k = k' := by
    intro i k k' z h1 h2
    refine hsep i k k' ?_
    calc ‖l i k - l i k'‖ = ‖(z - l i k') - (z - l i k)‖ := by congr 1; ring
      _ ≤ ‖z - l i k'‖ + ‖z - l i k‖ := norm_sub_le _ _
      _ < 3 * ε := by linarith
  -- continuity of `z ↦ conj(z)⁻¹` at the eigenvalues
  obtain ⟨δ, hδ, hδε, hinv⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ i k (z : ℂ), ‖z - l i k‖ < δ →
      ‖(star z)⁻¹ - (star (l i k))⁻¹‖ < ε := by
    have hc : ∀ x : ι × Fin n, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : ℂ, ‖z - l x.1 x.2‖ < δ →
        ‖(star z)⁻¹ - (star (l x.1 x.2))⁻¹‖ < ε := by
      intro x
      have hcont : ContinuousAt (fun z : ℂ => (star z)⁻¹) (l x.1 x.2) :=
        continuous_star.continuousAt.inv₀ (star_ne_zero.2 (hl0 _ _))
      obtain ⟨δ₀, hδ₀, h⟩ := Metric.continuousAt_iff.1 hcont ε hε
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ z hz
      have h1 := h (x := z) (by rw [dist_eq_norm]; exact hz.trans hδ.2)
      rwa [dist_eq_norm] at h1
    obtain ⟨δ, h1, h2, h3⟩ :=
      ((Filter.eventually_all.2 hc).and
        ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioc 0 ε from Ioc_mem_nhdsGT hε).and
          self_mem_nhdsWithin)).exists
    exact ⟨δ, h3, h2.2, fun i k z hz => h1 (i, k) z hz⟩
  -- diagonal coordinates on the centralizer
  set dco : pointCentralizer ι n p γ₀ → ι → Fin n → ℂ := fun u i k =>
    (((P⁻¹ : Aˣ) : A) * unitaryMatrices ι n p u * P) i k k with hdco
  have hdiag : ∀ u : pointCentralizer ι n p γ₀,
      ((P⁻¹ : Aˣ) : A) * unitaryMatrices ι n p u * P = diagonalMatrices (dco u) := by
    intro u
    have hu : Commute (unitaryMatrices ι n p u) (unitaryMatrices ι n p γ₀) :=
      mem_pointCentralizer_iff_commute.1 u.2
    have hc : Commute (((P⁻¹ : Aˣ) : A) * unitaryMatrices ι n p u * P)
        (((P⁻¹ : Aˣ) : A) * unitaryMatrices ι n p γ₀ * P) := by
      unfold Commute SemiconjBy
      calc _ = ((P⁻¹ : Aˣ) : A) * (unitaryMatrices ι n p u * unitaryMatrices ι n p γ₀) * P := by
            simp only [mul_assoc, Units.mul_inv_cancel_left]
        _ = ((P⁻¹ : Aˣ) : A) * (unitaryMatrices ι n p γ₀ * unitaryMatrices ι n p u) * P := by
            rw [hu.eq]
        _ = _ := by simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [hΛ] at hc
    funext i
    exact eq_diagonal_of_commute_diagonal (hl i) (congrFun hc.eq i)
  have hueq : ∀ u : pointCentralizer ι n p γ₀,
      unitaryMatrices ι n p u = (P : A) * diagonalMatrices (dco u) * ((P⁻¹ : Aˣ) : A) := by
    intro u
    rw [← hdiag u]
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  have hchar : ∀ (u : pointCentralizer ι n p γ₀) i,
      (unitaryMatrices ι n p u i).charpoly = ∏ k, (X - C (dco u i k)) := by
    intro u i
    rw [congrFun (hueq u) i]
    exact charpoly_conj_diagonal (unitFactor P i) (dco u i)
  have hcont : ∀ i k, Continuous fun u : pointCentralizer ι n p γ₀ => dco u i k := by
    intro i k
    have h1 : Continuous fun u : pointCentralizer ι n p γ₀ => unitaryMatrices ι n p u :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have h2 : Continuous fun u : pointCentralizer ι n p γ₀ =>
        ((P⁻¹ : Aˣ) : A) * unitaryMatrices ι n p u * P :=
      (continuous_const.mul h1).mul continuous_const
    exact ((continuous_apply i).comp h2).matrix_elem k k
  set U : Set (pointCentralizer ι n p γ₀) := {u | ∀ i k, ‖dco u i k - l i k‖ < ε} with hU
  have hinjU : ∀ u ∈ U, ∀ i, Function.Injective (dco u i) := by
    intro u hu i k k' h
    exact hclose i k k' (dco u i k) (hu i k) (by rw [h]; linarith [hu i k'])
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · have hU' : U = ⋂ i, ⋂ k, {u | ‖dco u i k - l i k‖ < ε} := by
      ext u
      simp only [hU, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hU']
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
      isOpen_lt ((hcont i k).sub continuous_const).norm continuous_const
  · refine ⟨⟨γ₀, mem_pointCentralizer_iff_commute.2 (Commute.refl _)⟩, ?_, rfl⟩
    intro i k
    have h1 : dco ⟨γ₀, mem_pointCentralizer_iff_commute.2 (Commute.refl _)⟩ i k = l i k := by
      simp only [hdco]
      rw [hΛ]
      simp [diagonalMatrices]
    rw [h1, sub_self, norm_zero]
    exact hε
  · intro u hu i
    rw [hchar u i, roots_prod_X_sub_C_fin]
    exact Multiset.Nodup.map (hinjU u hu i) Finset.univ.nodup
  · intro u hu u' hu' h
    have hd : dco u = dco u' := by
      funext i k
      have hr := congrArg Polynomial.roots (h i)
      rw [hchar u i, hchar u' i, roots_prod_X_sub_C_fin, roots_prod_X_sub_C_fin] at hr
      have hmem : dco u i k ∈ Finset.univ.val.map (dco u' i) := by
        rw [← hr]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
      obtain ⟨k', _, hk'⟩ := Multiset.mem_map.1 hmem
      have hkk : k' = k := hclose i k' k (dco u i k) (by rw [← hk']; exact hu' i k')
        (by linarith [hu i k])
      rw [← hk', hkk]
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change unitaryMatrices ι n p u = unitaryMatrices ι n p u'
    rw [hueq u, hueq u', hd]
  · set N : Set (ι → Fin n → ℂ) := {z | ∀ i k,
      ‖l i k ^ n + ∑ m : Fin n, z i m * l i k ^ (m : ℕ)‖ < δ ^ n} with hN
    have hNo : IsOpen N := by
      have hN' : N = ⋂ i, ⋂ k, {z : ι → Fin n → ℂ |
          ‖l i k ^ n + ∑ m : Fin n, z i m * l i k ^ (m : ℕ)‖ < δ ^ n} := by
        ext z
        simp only [hN, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [hN']
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
        isOpen_lt (Continuous.norm ?_) continuous_const
      exact continuous_const.add (continuous_finsetSum _ fun m _ =>
        ((continuous_apply_apply i m).mul continuous_const))
    refine ⟨N, hNo.mem_nhds fun i k => ?_, fun g hg => ?_⟩
    · have h0 := hroot i k
      rw [Polynomial.IsRoot, eval_charpoly_eq_sum] at h0
      rw [h0, norm_zero]
      exact pow_pos hδ n
    -- the eigenvalues of `g` near those of `γ₀`
    have hev : ∀ i k, ‖(unitaryMatrices ι n p g i).charpoly.eval (l i k)‖ <
        δ ^ (unitaryMatrices ι n p g i).charpoly.natDegree := by
      intro i k
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, eval_charpoly_eq_sum]
      exact hg i k
    choose ν hνroot hνnear using fun i k =>
      Langlands.Plancherel.complexPolynomial_exists_mem_roots_norm_sub_lt (Matrix.charpoly_monic _) (l i k) hδ.le
        (hev i k)
    have hνε : ∀ i k, ‖ν i k - l i k‖ < ε := fun i k => by
      rw [norm_sub_rev]
      exact (hνnear i k).trans_le hδε
    have hνinj : ∀ i, Function.Injective (ν i) := by
      intro i k k' h
      exact hclose i k k' (ν i k) (hνε i k) (by rw [h]; linarith [hνε i k'])
    have hνroot' : ∀ i k, (unitaryMatrices ι n p g i).charpoly.IsRoot (ν i k) := fun i k =>
      Polynomial.isRoot_of_mem_roots (hνroot i k)
    have hν0 : ∀ i k, ν i k ≠ 0 := fun i k =>
      ne_zero_of_isRoot_charpoly (unitFactor (g : Aˣ) i).isUnit (hνroot' i k)
    choose P' hP' using fun i => exists_mul_eq_mul_diagonal (hνinj i) (hνroot' i)
    have hgroots : ∀ i, (unitaryMatrices ι n p g i).charpoly.roots =
        Finset.univ.val.map (ν i) := fun i => roots_charpoly_of_mul_eq_mul_diagonal (hP' i)
    -- the eigenvalues of `g` satisfy the relation of those of `γ₀`
    have hQν : ∀ i a b, star (ν i a) * (σ (P : A) * P) i a b * ν i b =
        (σ (P : A) * P) i a b := by
      intro i a b
      by_cases hab : (σ (P : A) * P) i a b = 0
      · rw [hab, mul_zero, zero_mul]
      have h1 : l i b = (star (l i a))⁻¹ := eq_inv_of_mul_eq_one_right (hQl i a b hab)
      have hw := isRoot_charpoly_inv_star g i (hνroot' i a)
      have hwmem : (star (ν i a))⁻¹ ∈ Finset.univ.val.map (ν i) := by
        rw [← hgroots i]
        exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hw
      obtain ⟨k', _, hk'⟩ := Multiset.mem_map.1 hwmem
      have hnear : ‖(star (ν i a))⁻¹ - l i b‖ < ε := by
        rw [h1]
        exact hinv i a (ν i a) (by rw [norm_sub_rev]; exact hνnear i a)
      have hkb : k' = b := hclose i k' b (ν i k') (hνε i k') (by rw [hk']; linarith)
      rw [← hkb, hk']
      have hs : star (ν i a) ≠ 0 := star_ne_zero.2 (hν0 i a)
      field_simp
    set dν := diagonalUnit ν hν0 with hdν
    have hvmem : P * dν * P⁻¹ ∈ G :=
      (conj_mem_unitary_iff_frame σ P dν).2 ((frame_condition_iff (p := p) P ν hν0).2 hQν)
    set v : G := ⟨P * dν * P⁻¹, hvmem⟩ with hv
    have hcomm : dν * dl = dl * dν := by
      apply Units.ext
      change diagonalMatrices ν * diagonalMatrices l = diagonalMatrices l * diagonalMatrices ν
      rw [diagonalMatrices_mul_diagonalMatrices, diagonalMatrices_mul_diagonalMatrices, mul_comm]
    have hvH : v ∈ pointCentralizer ι n p γ₀ := by
      rw [mem_pointCentralizer_iff_commute]
      have h1 : (P * dν * P⁻¹) * (P * dl * P⁻¹) = (P * dl * P⁻¹) * (P * dν * P⁻¹) := by
        calc (P * dν * P⁻¹) * (P * dl * P⁻¹) = P * (dν * dl) * P⁻¹ := by group
          _ = P * (dl * dν) * P⁻¹ := by rw [hcomm]
          _ = (P * dl * P⁻¹) * (P * dν * P⁻¹) := by group
      have h2 := congrArg Units.val h1
      rw [← hγ] at h2
      exact h2
    refine ⟨⟨v, hvH⟩, ?_, ?_⟩
    · intro i k
      have h1 : ((P⁻¹ : Aˣ) : A) * unitaryMatrices ι n p v * P = diagonalMatrices ν := by
        change (((P⁻¹ * (P * dν * P⁻¹) * P : Aˣ)) : A) = _
        rw [show P⁻¹ * (P * dν * P⁻¹) * P = dν by group]
        rfl
      have h2 : dco ⟨v, hvH⟩ i k = ν i k := by
        simp only [hdco]
        rw [h1]
        simp [diagonalMatrices]
      rw [h2]
      exact hνε i k
    · set P'' : Aˣ := unitOfFactors P'
      have hg : (g : Aˣ) = P'' * dν * P''⁻¹ := by
        apply Units.ext
        have h1 : unitaryMatrices ι n p g * (P'' : A) = (P'' : A) * diagonalMatrices ν := by
          funext i
          exact hP' i
        change unitaryMatrices ι n p g = (P'' : A) * diagonalMatrices ν * ((P''⁻¹ : Aˣ) : A)
        rw [← h1, mul_assoc, Units.mul_inv, mul_one]
      refine isConj_iff.2 ⟨P'' * P⁻¹, ?_⟩
      change P'' * P⁻¹ * (P * dν * P⁻¹) * (P'' * P⁻¹)⁻¹ = (g : Aˣ)
      rw [hg]
      group

end Slice

end

end Langlands.RealReductive
