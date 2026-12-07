import Langlands.GroupScheme.Rational.RealPointComponentsFinite
import Langlands.Representation.RealReductive.LieAlgebra
import Langlands.Group.InternalPolarFactors

/-!
# Polar factors in a linear real reductive group

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` this module realizes `G` by
real matrices in which `†` becomes the transpose, and factors every element of `G` as a
`†`-unitary element times a positive definite element of `G` (Wallach, *Real Reductive
Groups I* (1988), 2.1.5 and the proof of Lemma 2.1.5, printed p. 44).

* `involutionTraceForm σ`: the symmetric bilinear form
  `B(x, y) = Tr(L_{σ(x) y}) + Tr(L_{σ(y) x})` of an involution `σ` of a real algebra; left
  multiplication by `a` has adjoint left multiplication by `σ a`, and `B` is positive
  definite when `σ` is positive.
* `RealReductiveGroup.regularRealization`: the left regular representation
  `𝔸 →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ`, `n = dim_ℝ 𝔸`, in a basis orthonormal for `B`, so
  that `regularRealization (x†) = (regularRealization x)ᵀ`;
  `RealReductiveGroup.regularUnits` is the induced closed embedding `𝔸ˣ → GL (Fin n) ℝ`.
* `RealReductiveGroup.isPolynomiallyDefined_regularHull`: the image of the hull is cut out
  by polynomials in the matrix entries and the entries of the inverse.
* `RealReductiveGroup.positivePower_mem_range`: the real powers of a positive definite
  element of the image of `G` stay in the image of `G`.
* `RealReductiveGroup.exists_polar`: every `g : G` is `k * a` with `k` in the Cartan fixed
  subgroup `R.maximalCompact` and the matrix of `a` positive definite.
* `RealReductiveGroup.isCompact_maximalCompact`: the Cartan fixed subgroup is compact.
-/

noncomputable section

universe u v

namespace Langlands.RealReductive

open Langlands.Shimura
open Langlands.GroupScheme.GeneralLinear
open Langlands.Group.AlgebraicMatrixPowers
open Langlands.Group.AlgebraicPolar
open Langlands.Group.MatrixPolarCompact
open Langlands.Group.PositivePowerPolynomial
open Matrix Topology Filter
open scoped ComplexOrder

/-! ## The symmetrized trace form of an involution -/

section TraceForm

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- The trace form `x ↦ Tr_{𝔸/ℝ}(L_x)` of the left regular representation of `𝔸`. -/
def regularTrace (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] : 𝔸 →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ 𝔸).comp (LinearMap.mul ℝ 𝔸)

theorem regularTrace_apply (x : 𝔸) :
    regularTrace 𝔸 x = LinearMap.trace ℝ 𝔸 (LinearMap.mulLeft ℝ x) :=
  rfl

/-- The symmetrized trace form `B(x, y) = Tr(L_{σ(x) y}) + Tr(L_{σ(y) x})` of an involution
`σ` of a real algebra. -/
def involutionTraceForm (σ : AlgebraInvolution ℝ 𝔸) : LinearMap.BilinForm ℝ 𝔸 :=
  LinearMap.mk₂ ℝ (fun x y => regularTrace 𝔸 (σ x * y) + regularTrace 𝔸 (σ y * x))
    (fun x₁ x₂ y => by simp only [σ.apply_add, add_mul, mul_add, map_add]; ring)
    (fun c x y => by
      simp only [σ.apply_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]; ring)
    (fun x y₁ y₂ => by simp only [σ.apply_add, add_mul, mul_add, map_add]; ring)
    (fun c x y => by
      simp only [σ.apply_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]; ring)

theorem involutionTraceForm_apply (σ : AlgebraInvolution ℝ 𝔸) (x y : 𝔸) :
    involutionTraceForm σ x y = regularTrace 𝔸 (σ x * y) + regularTrace 𝔸 (σ y * x) :=
  rfl

theorem involutionTraceForm_comm (σ : AlgebraInvolution ℝ 𝔸) (x y : 𝔸) :
    involutionTraceForm σ x y = involutionTraceForm σ y x := by
  simp only [involutionTraceForm_apply]
  ring

/-- Left multiplication by `a` has adjoint left multiplication by `σ a`. -/
theorem involutionTraceForm_mul_left (σ : AlgebraInvolution ℝ 𝔸) (a x y : 𝔸) :
    involutionTraceForm σ (a * x) y = involutionTraceForm σ x (σ a * y) := by
  simp only [involutionTraceForm_apply, σ.apply_mul, σ.apply_apply, mul_assoc]

/-- For a positive involution the symmetrized trace form is positive definite. -/
theorem involutionTraceForm_self_pos {σ : AlgebraInvolution ℝ 𝔸} (hσ : σ.IsPositive)
    {x : 𝔸} (hx : x ≠ 0) : 0 < involutionTraceForm σ x x := by
  rw [involutionTraceForm_apply, regularTrace_apply]
  have := hσ x hx
  linarith

/-- In a basis orthonormal for `involutionTraceForm σ`, the coordinates of `y` are its
products with the basis vectors. -/
theorem repr_eq_involutionTraceForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : AlgebraInvolution ℝ 𝔸} {b : Module.Basis ι ℝ 𝔸}
    (hb : ∀ i j, involutionTraceForm σ (b i) (b j) = if i = j then 1 else 0) (y : 𝔸) (i : ι) :
    b.repr y i = involutionTraceForm σ (b i) y := by
  rw [← congrArg (involutionTraceForm σ (b i)) (b.sum_repr y)]
  simp only [map_sum, map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- In a basis orthonormal for `involutionTraceForm σ`, the matrix of left multiplication by
`σ x` is the transpose of that of `x`. -/
theorem leftMulMatrix_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : AlgebraInvolution ℝ 𝔸} {b : Module.Basis ι ℝ 𝔸}
    (hb : ∀ i j, involutionTraceForm σ (b i) (b j) = if i = j then 1 else 0) (x : 𝔸) :
    Algebra.leftMulMatrix b (σ x) = (Algebra.leftMulMatrix b x)ᵀ := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul,
    repr_eq_involutionTraceForm hb, repr_eq_involutionTraceForm hb,
    involutionTraceForm_comm σ (b j), involutionTraceForm_mul_left]

variable [FiniteDimensional ℝ 𝔸]

/-- A positive involution has a basis orthonormal for its symmetrized trace form. -/
theorem exists_involutionTraceForm_orthonormal {σ : AlgebraInvolution ℝ 𝔸}
    (hσ : σ.IsPositive) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ 𝔸)) ℝ 𝔸,
      ∀ i j, involutionTraceForm σ (b i) (b j) = if i = j then 1 else 0 := by
  have hsymm : LinearMap.IsSymm (involutionTraceForm σ) :=
    LinearMap.isSymm_def.mpr fun x y => involutionTraceForm_comm σ x y
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hpos : ∀ i, 0 < involutionTraceForm σ (v i) (v i) := fun i =>
    involutionTraceForm_self_pos hσ (v.ne_zero i)
  have hsq : ∀ i, 0 < Real.sqrt (involutionTraceForm σ (v i) (v i)) := fun i =>
    Real.sqrt_pos.mpr (hpos i)
  have hw : ∀ i, IsUnit (Real.sqrt (involutionTraceForm σ (v i) (v i)))⁻¹ := fun i =>
    (inv_ne_zero (hsq i).ne').isUnit
  refine ⟨v.isUnitSMul hw, fun i j => ?_⟩
  simp only [Module.Basis.isUnitSMul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  · rw [show involutionTraceForm σ (v i) (v j) = 0 from hv h, mul_zero, mul_zero]

end TraceForm

/-! ## Polynomial functions of invertible matrices -/

section Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A linear function of the entries of an invertible matrix is a polynomial in the
coordinates `values`. -/
theorem exists_eval_values_eq_entry (ℓ : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    ∃ q : MvPolynomial (Coordinate n) ℝ, ∀ M : GL n ℝ,
      MvPolynomial.eval (values M) q = ℓ (M : Matrix n n ℝ) := by
  refine ⟨∑ i, ∑ j, MvPolynomial.C (ℓ (Matrix.single i j 1)) *
    MvPolynomial.X (Coordinate.entry i j), fun M => ?_⟩
  conv_rhs => rw [Matrix.matrix_eq_sum_single (M : Matrix n n ℝ)]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, values]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j ((M : Matrix n n ℝ) i j) =
      (M : Matrix n n ℝ) i j • Matrix.single i j 1 by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- A linear function of the entries of the inverse of an invertible matrix is a polynomial
in the coordinates `values`. -/
theorem exists_eval_values_eq_inverseEntry (ℓ : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    ∃ q : MvPolynomial (Coordinate n) ℝ, ∀ M : GL n ℝ,
      MvPolynomial.eval (values M) q = ℓ ((M⁻¹ : GL n ℝ) : Matrix n n ℝ) := by
  refine ⟨∑ i, ∑ j, MvPolynomial.C (ℓ (Matrix.single i j 1)) *
    MvPolynomial.X (Coordinate.inverseEntry i j), fun M => ?_⟩
  conv_rhs => rw [Matrix.matrix_eq_sum_single ((M⁻¹ : GL n ℝ) : Matrix n n ℝ)]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, values]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (((M⁻¹ : GL n ℝ) : Matrix n n ℝ) i j) =
      ((M⁻¹ : GL n ℝ) : Matrix n n ℝ) i j • Matrix.single i j 1 by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- A polynomial function on `𝔸`, composed with a linear map from matrices to `𝔸`, is a
polynomial in the coordinates `values`. -/
theorem exists_eval_values_eq_polynomialFunction {𝔸 : Type u} [AddCommGroup 𝔸] [Module ℝ 𝔸]
    (ψ : Matrix n n ℝ →ₗ[ℝ] 𝔸) {p : 𝔸 → ℝ} (hp : p ∈ polynomialFunctions 𝔸) :
    ∃ q : MvPolynomial (Coordinate n) ℝ, ∀ M : GL n ℝ,
      MvPolynomial.eval (values M) q = p (ψ (M : Matrix n n ℝ)) := by
  induction hp using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ℓ, rfl⟩ := hf
    exact exists_eval_values_eq_entry (ℓ ∘ₗ ψ)
  | algebraMap c => exact ⟨MvPolynomial.C c, fun M => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨q₁, h₁⟩ := hf
    obtain ⟨q₂, h₂⟩ := hg
    exact ⟨q₁ + q₂, fun M => by simp [h₁, h₂]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨q₁, h₁⟩ := hf
    obtain ⟨q₂, h₂⟩ := hg
    exact ⟨q₁ * q₂, fun M => by simp [h₁, h₂]⟩

/-- A subgroup of `GL n ℝ` that is the common zero set of functions which are polynomials in
the coordinates `values` is polynomially defined. -/
theorem isPolynomiallyDefined_of_forall_eq_zero (H : Subgroup (GL n ℝ)) (E : Set (GL n ℝ → ℝ))
    (hE : ∀ f ∈ E, ∃ q : MvPolynomial (Coordinate n) ℝ, ∀ M : GL n ℝ,
      MvPolynomial.eval (values M) q = f M)
    (hH : ∀ M, M ∈ H ↔ ∀ f ∈ E, f M = 0) : IsPolynomiallyDefined H := by
  refine ⟨{q | ∃ f ∈ E, ∀ M, MvPolynomial.eval (values M) q = f M}, fun M => ?_⟩
  rw [hH]
  constructor
  · rintro h q ⟨f, hf, hq⟩
    rw [hq]
    exact h f hf
  · intro h f hf
    obtain ⟨q, hq⟩ := hE f hf
    rw [← hq M]
    exact h q ⟨f, hf, hq⟩

end Polynomial

/-! ## Real powers of positive definite matrices -/

section Powers

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type} [Fintype n] [DecidableEq n]

theorem continuous_diagonalPower (x : n → ℝ) (hx : ∀ i, 0 < x i) :
    Continuous (diagonalPower (𝕜 := 𝕜) x hx) := by
  have hp : ∀ i, Continuous fun r : ℝ => x i ^ r := fun i =>
    continuous_const.rpow continuous_id fun _ => Or.inl (hx i).ne'
  have hc : ∀ i, Continuous fun r : ℝ => powerPoint (𝕜 := 𝕜) x r i := fun i =>
    RCLike.continuous_ofReal.comp (hp i)
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · show Continuous fun r => Matrix.diagonal (powerPoint (𝕜 := 𝕜) x r)
    exact Continuous.matrix_diagonal (continuous_pi hc)
  · show Continuous fun r => Matrix.diagonal (fun i => (powerPoint (𝕜 := 𝕜) x r i)⁻¹)
    refine Continuous.matrix_diagonal (continuous_pi fun i => (hc i).inv₀ fun r => ?_)
    exact RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hx i) r).ne'

attribute [simp] Langlands.Group.AlgebraicPolar.positivePower_zero

theorem positivePower_natCast_mul (g : GL n 𝕜) (hg : g.val.PosDef) (m : ℕ) (s : ℝ) :
    positivePower g hg ((m : ℝ) * s) = positivePower g hg s ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, positivePower_add, ih, pow_succ]

end Powers

/-! ## The regular realization of a linear real reductive group -/

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A basis of `𝔸` orthonormal for the symmetrized trace form of `†`. -/
def regularBasis : Module.Basis (Fin (Module.finrank ℝ 𝔸)) ℝ 𝔸 :=
  Classical.choose (exists_involutionTraceForm_orthonormal R.dagger_isPositive)

theorem regularBasis_orthonormal (i j : Fin (Module.finrank ℝ 𝔸)) :
    involutionTraceForm R.dagger (R.regularBasis i) (R.regularBasis j) =
      if i = j then 1 else 0 :=
  Classical.choose_spec (exists_involutionTraceForm_orthonormal R.dagger_isPositive) i j

/-- The left regular representation of `𝔸` in the matrices of `regularBasis`. -/
def regularRealization :
    𝔸 →ₐ[ℝ] Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℝ :=
  Algebra.leftMulMatrix R.regularBasis

theorem regularRealization_injective : Function.Injective R.regularRealization :=
  Algebra.leftMulMatrix_injective _

/-- `†` becomes the transpose. -/
theorem regularRealization_dagger (x : 𝔸) :
    R.regularRealization (R.dagger x) = (R.regularRealization x)ᵀ :=
  leftMulMatrix_involution R.regularBasis_orthonormal x

theorem regularRealization_dagger_eq_star (x : 𝔸) :
    R.regularRealization (R.dagger x) = star (R.regularRealization x) := by
  rw [regularRealization_dagger, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The regular realization of the units of `𝔸`. -/
def regularUnits : 𝔸ˣ →* GL (Fin (Module.finrank ℝ 𝔸)) ℝ :=
  Units.map R.regularRealization.toMonoidHom

@[simp] theorem regularUnits_val (u : 𝔸ˣ) :
    (R.regularUnits u : Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℝ) =
      R.regularRealization u :=
  rfl

theorem regularUnits_dagger (u : 𝔸ˣ) :
    R.regularUnits (R.dagger.units u) = star (R.regularUnits u) :=
  Units.ext (by
    rw [regularUnits_val, Units.coe_star, regularUnits_val, AlgebraInvolution.units_val,
      regularRealization_dagger_eq_star])

/-- The regular realization of `𝔸ˣ` is a closed embedding. -/
theorem isClosedEmbedding_regularUnits : IsClosedEmbedding R.regularUnits := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have hρ : IsClosedEmbedding R.regularRealization.toLinearMap :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr R.regularRealization_injective)
  exact IsClosedEmbedding.units_map (f := R.regularRealization.toMonoidHom) hρ

/-- The image of the hull in `GL (Fin n) ℝ`. -/
def regularHull : Subgroup (GL (Fin (Module.finrank ℝ 𝔸)) ℝ) :=
  R.hull.map R.regularUnits

/-- The image of the hull is cut out by polynomials in the matrix entries and the entries of
the inverse: the linear equations of the image of `𝔸` for the matrix and its inverse, and the
equations of the hull composed with a linear left inverse of `regularRealization`. -/
theorem isPolynomiallyDefined_regularHull : IsPolynomiallyDefined R.regularHull := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective R.regularRealization.toLinearMap
    (LinearMap.ker_eq_bot.mpr R.regularRealization_injective)
  have hψρ : ∀ x, ψ (R.regularRealization x) = x := fun x => LinearMap.congr_fun hψ x
  set ρ := R.regularRealization with hρ
  set ℓ : Fin (Module.finrank ℝ 𝔸) → Fin (Module.finrank ℝ 𝔸) →
      Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℝ →ₗ[ℝ] ℝ :=
    fun i j => Matrix.entryLinearMap ℝ ℝ i j ∘ₗ (ρ.toLinearMap ∘ₗ ψ - LinearMap.id) with hℓ
  have hℓapp : ∀ i j M, ℓ i j M = (ρ (ψ M) - M) i j := fun i j M => rfl
  let E : Set (GL (Fin (Module.finrank ℝ 𝔸)) ℝ → ℝ) :=
    {f | (∃ i j, f = fun M : GL (Fin (Module.finrank ℝ 𝔸)) ℝ => ℓ i j (M : Matrix _ _ ℝ)) ∨
      (∃ i j, f = fun M : GL (Fin (Module.finrank ℝ 𝔸)) ℝ =>
        ℓ i j ((M⁻¹ : GL _ ℝ) : Matrix _ _ ℝ)) ∨
      (∃ p ∈ R.equations, f = fun M : GL (Fin (Module.finrank ℝ 𝔸)) ℝ =>
        p (ψ (M : Matrix _ _ ℝ)))}
  refine isPolynomiallyDefined_of_forall_eq_zero _ E ?_ fun M => ?_
  · rintro f (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact exists_eval_values_eq_entry (ℓ i j)
    · exact exists_eval_values_eq_inverseEntry (ℓ i j)
    · exact exists_eval_values_eq_polynomialFunction ψ (R.equations_le hp)
  have key : (∀ f ∈ E, f M = 0) ↔ ρ (ψ (M : Matrix _ _ ℝ)) = M ∧
      ρ (ψ ((M⁻¹ : GL _ ℝ) : Matrix _ _ ℝ)) = ((M⁻¹ : GL _ ℝ) : Matrix _ _ ℝ) ∧
      ∀ p ∈ R.equations, p (ψ (M : Matrix _ _ ℝ)) = 0 := by
    constructor
    · intro h
      refine ⟨?_, ?_, fun p hp => h _ (Or.inr (Or.inr ⟨p, hp, rfl⟩))⟩
      · ext i j
        have := h _ (Or.inl ⟨i, j, rfl⟩)
        rw [hℓapp, Matrix.sub_apply, sub_eq_zero] at this
        exact this
      · ext i j
        have := h _ (Or.inr (Or.inl ⟨i, j, rfl⟩))
        rw [hℓapp, Matrix.sub_apply, sub_eq_zero] at this
        exact this
    · rintro ⟨h₁, h₂, h₃⟩ f (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨p, hp, rfl⟩)
      · simp only [hℓapp, h₁, sub_self, Matrix.zero_apply]
      · simp only [hℓapp, h₂, sub_self, Matrix.zero_apply]
      · exact h₃ p hp
  rw [key]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨by rw [regularUnits_val, hψρ], ?_, fun p hp => ?_⟩
    · rw [← map_inv, regularUnits_val, hψρ]
    · rw [regularUnits_val, hψρ]
      exact (R.mem_hull u).mp hu p hp
  · rintro ⟨h₁, h₂, h₃⟩
    have hxy : ψ (M : Matrix _ _ ℝ) * ψ ((M⁻¹ : GL _ ℝ) : Matrix _ _ ℝ) = 1 :=
      R.regularRealization_injective (by rw [map_mul, ← hρ, h₁, h₂, map_one, Units.mul_inv])
    have hyx : ψ ((M⁻¹ : GL _ ℝ) : Matrix _ _ ℝ) * ψ (M : Matrix _ _ ℝ) = 1 :=
      R.regularRealization_injective (by rw [map_mul, ← hρ, h₁, h₂, map_one, Units.inv_mul])
    refine ⟨⟨_, _, hxy, hyx⟩, (R.mem_hull _).mpr fun p hp => h₃ p hp, Units.ext ?_⟩
    exact h₁

theorem star_mem_regularHull {M : GL (Fin (Module.finrank ℝ 𝔸)) ℝ} (hM : M ∈ R.regularHull) :
    star M ∈ R.regularHull := by
  obtain ⟨u, hu, rfl⟩ := hM
  exact ⟨R.dagger.units u, R.dagger_mem_hull u hu, R.regularUnits_dagger u⟩

/-! ## The matrix realization of `G` -/

/-- The realization `G → 𝔸ˣ → GL (Fin n) ℝ` of `G` by real matrices. -/
def matrixRealization : G →* GL (Fin (Module.finrank ℝ 𝔸)) ℝ :=
  R.regularUnits.comp R.toUnits

theorem isClosedEmbedding_matrixRealization : IsClosedEmbedding R.matrixRealization :=
  R.isClosedEmbedding_regularUnits.comp R.isClosedEmbedding

theorem matrixRealization_range_le : R.matrixRealization.range ≤ R.regularHull := by
  rintro _ ⟨g, rfl⟩
  exact ⟨R.toUnits g, R.toUnits_mem_hull g, rfl⟩

/-- The image of `G` is stable under the transpose. -/
theorem exists_matrixRealization_eq_star (g : G) :
    ∃ g' : G, R.matrixRealization g' = star (R.matrixRealization g) := by
  obtain ⟨g', hg'⟩ := R.dagger_mem_range g
  exact ⟨g', by simp only [matrixRealization, MonoidHom.comp_apply, hg', regularUnits_dagger]⟩

/-- The Cartan fixed subgroup is the inverse image of the orthogonal group. -/
theorem unitarySubgroup_matrixRealization :
    unitarySubgroup R.matrixRealization = R.maximalCompact := by
  ext g
  rw [mem_unitarySubgroup, Matrix.mem_unitaryGroup_iff', mem_maximalCompact_iff_dagger_mul_self]
  change star (R.regularRealization (R.toUnits g : 𝔸)) * R.regularRealization (R.toUnits g : 𝔸) =
    1 ↔ _
  rw [← regularRealization_dagger_eq_star, ← map_mul, ← map_one R.regularRealization,
    R.regularRealization_injective.eq_iff]

/-- **The Cartan fixed subgroup is compact** (Wallach 1988, 2.1.5: `K₀ = G₀ ∩ O(n)`). -/
theorem isCompact_maximalCompact : IsCompact (R.maximalCompact : Set G) := by
  rw [← R.unitarySubgroup_matrixRealization]
  exact isCompact_unitarySubgroup _ R.isClosedEmbedding_matrixRealization

/-- **Real powers stay in `G`.** Every real power of a positive definite element of the image
of `G` lies in the image of `G`: the powers lie in the polynomially defined image of the hull,
the image of `G` is open in it, and a power `P r` is the `2 ^ m`-th power of `P (r / 2 ^ m)`,
which tends to `1`. -/
theorem positivePower_mem_range {N : GL (Fin (Module.finrank ℝ 𝔸)) ℝ}
    (hNG : N ∈ R.matrixRealization.range) (hN : N.val.PosDef) (r : ℝ) :
    positivePower N hN r ∈ R.matrixRealization.range := by
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp R.isOpen_range
  obtain ⟨V, hV, hVeq⟩ := R.isClosedEmbedding_regularUnits.isInducing.isOpen_iff.mp hU
  have hmemV : ∀ h ∈ R.hull, R.regularUnits h ∈ V ↔ h ∈ R.toUnits.range := by
    intro h hh
    have hs : (⟨h, hh⟩ : R.hull) ∈ ((R.toUnits.range.subgroupOf R.hull : Subgroup R.hull) :
        Set R.hull) ↔ h ∈ R.toUnits.range := Subgroup.mem_subgroupOf
    rw [← hs, ← hUeq, Set.mem_preimage, ← hVeq, Set.mem_preimage]
  have h1V : (1 : GL (Fin (Module.finrank ℝ 𝔸)) ℝ) ∈ V := by
    rw [← map_one R.regularUnits, hmemV 1 R.hull.one_mem]
    exact R.toUnits.range.one_mem
  have hPhull : ∀ s, positivePower N hN s ∈ R.regularHull := fun s =>
    positivePower_mem _ R.isPolynomiallyDefined_regularHull N hN (R.matrixRealization_range_le hNG) s
  have ht : Tendsto (fun m : ℕ => r * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul r
  have hPt : Tendsto (fun m : ℕ => positivePower N hN (r * (1 / 2 : ℝ) ^ m)) atTop (𝓝 1) := by
    rw [← Langlands.Group.AlgebraicPolar.positivePower_zero N hN]
    exact ((Langlands.Group.AlgebraicPolar.continuous_positivePower N hN).tendsto 0).comp ht
  obtain ⟨m, hm⟩ := (hPt.eventually (hV.mem_nhds h1V)).exists
  obtain ⟨h, hh, hPh⟩ := hPhull (r * (1 / 2 : ℝ) ^ m)
  obtain ⟨g₁, hg₁⟩ := (hmemV h hh).mp (by rw [hPh]; exact hm)
  have hpow : positivePower N hN r = positivePower N hN (r * (1 / 2 : ℝ) ^ m) ^ (2 ^ m) := by
    rw [← positivePower_natCast_mul]
    congr 1
    push_cast
    rw [mul_left_comm, ← mul_pow]
    norm_num
  refine ⟨g₁ ^ (2 ^ m), ?_⟩
  rw [map_pow, hpow, ← hPh, ← hg₁]
  rfl

/-- **Polar factors in `G`** (Wallach 1988, proof of Lemma 2.1.5): every `g : G` is `k * a`
with `k` in the Cartan fixed subgroup and the matrix of `a` positive definite; `a` is the
positive square root of `g† g`. -/
theorem exists_polar (g : G) :
    ∃ k a : G, k ∈ R.maximalCompact ∧
      (R.matrixRealization a : Matrix (Fin (Module.finrank ℝ 𝔸))
        (Fin (Module.finrank ℝ 𝔸)) ℝ).PosDef ∧ g = k * a := by
  set M := R.matrixRealization g with hM
  have hN : (star M * M).val.PosDef :=
    Matrix.PosDef.conjTranspose_mul_self M.val (Matrix.mulVec_injective_of_isUnit M.isUnit)
  have hNG : star M * M ∈ R.matrixRealization.range := by
    obtain ⟨g', hg'⟩ := R.exists_matrixRealization_eq_star g
    exact ⟨g' * g, by rw [map_mul, hg']⟩
  obtain ⟨a, ha⟩ := R.positivePower_mem_range hNG hN (1 / 2)
  have hapos := positivePower_posDef (star M * M) hN (1 / 2)
  have hsq := positivePower_half_sq (star M * M) hN
  rw [← ha] at hapos hsq
  have hsa : star (R.matrixRealization a) = R.matrixRealization a :=
    Units.ext hapos.isHermitian.star_eq
  refine ⟨g * a⁻¹, a, ?_, hapos, (inv_mul_cancel_right g a).symm⟩
  rw [← unitarySubgroup_matrixRealization, mem_unitarySubgroup, map_mul, map_inv, Units.val_mul]
  exact (Units.mul_inv_mem_unitary _ _).mpr (by rw [hsa, hsq])

end RealReductiveGroup

end Langlands.RealReductive
