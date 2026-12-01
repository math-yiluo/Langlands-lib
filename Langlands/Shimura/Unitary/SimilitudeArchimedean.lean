import Langlands.Shimura.Unitary.SimilitudeLieAlgebra
import Langlands.Shimura.Unitary.RealPositivity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The archimedean data of the Harris similitude group

Let `D` be a central simple algebra with involution of the second kind over a CM field, as in
`CentralSimpleUnitaryData`, with Harris signature charts `C` (signature `(n - 1, 1)` at the
distinguished real place and `(n, 0)` at the others), and let `GG` be the similitude group of
`σ = D.rationalInvolution` (Kottwitz 1992, §1, printed p. 654), with real points
`GG(ℝ) = σ.Points ℝ`. This file defines

* the real Lie algebra `𝔤 = {X ∈ ℝ ⊗_ℚ A : X + X* ∈ ℝ · 1}` of `GG(ℝ)`
  (`CentralSimpleUnitaryData.realLieAlgebra`), its adjoint action
  (`CentralSimpleUnitaryData.realAdjoint`) and its complexification `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`
  (`CentralSimpleUnitaryData.complexLieAlgebra`);
* Kottwitz's homomorphism `h₀ : ℂ → ℝ ⊗_ℚ A` (`CentralSimpleUnitaryData.kottwitzRealHom`), the
  Library's `D.realPositiveKottwitzHom C`, and the group
  `K_∞ = {g ∈ GG(ℝ) : g h₀(z) g⁻¹ = h₀(z) for all z ∈ ℂˣ}`
  (`CentralSimpleUnitaryData.archimedeanCentralizer`), the centralizer of `h` in `GG(ℝ)`;
* the Lie algebra `𝔨 = {X ∈ 𝔤 : X h₀(z) = h₀(z) X}` of `K_∞`
  (`CentralSimpleUnitaryData.archimedeanCentralizerLie`) and the complex Lie subalgebra
  `𝔨_ℂ ⊆ 𝔤_ℂ` it spans (`CentralSimpleUnitaryData.complexArchimedeanCentralizerLie`);
* the exponential map `exp : 𝔤 → GG(ℝ)` (`CentralSimpleUnitaryData.pointsExp`), computed by the
  exponential series in the real matrix model `D.realMatrixEquiv C` of `ℝ ⊗_ℚ A`, with
  `exp(𝔨) ⊆ K_∞`, `exp(Ad(g) X) = g exp(X) g⁻¹` and `d/dt exp(tX)|_{t=0} = X`.

See `SimilitudeArchimedean.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AlgebraInvolution

section Exponential

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℝ 𝔸]

/-- An involution, viewed as a ring homomorphism into the opposite ring. -/
def toOpRingHom (τ : AlgebraInvolution ℝ 𝔸) : 𝔸 →+* 𝔸ᵐᵒᵖ where
  toFun a := MulOpposite.op (τ a)
  map_one' := by rw [τ.apply_one, MulOpposite.op_one]
  map_mul' a b := by rw [τ.apply_mul, MulOpposite.op_mul]
  map_zero' := by rw [τ.apply_zero, MulOpposite.op_zero]
  map_add' a b := by rw [τ.apply_add, MulOpposite.op_add]

/-- A real algebra involution of a finite-dimensional real Banach algebra commutes with the
exponential series. -/
theorem apply_exp (τ : AlgebraInvolution ℝ 𝔸) (x : 𝔸) :
    τ (NormedSpace.exp x) = NormedSpace.exp (τ x) := by
  have hc : Continuous τ.toOpRingHom :=
    MulOpposite.continuous_op.comp τ.linear.continuous_of_finiteDimensional
  have h := NormedSpace.map_exp τ.toOpRingHom hc x
  change MulOpposite.op (τ (NormedSpace.exp x)) = NormedSpace.exp (MulOpposite.op (τ x)) at h
  rw [NormedSpace.exp_op] at h
  exact MulOpposite.op_injective h

end Exponential

end AlgebraInvolution

namespace CentralSimpleUnitaryData

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- **The real Lie algebra** `𝔤 = {X ∈ ℝ ⊗_ℚ A : X + X* ∈ ℝ · 1}` of the similitude group
`GG(ℝ) = D.rationalInvolution.Points ℝ`, under the commutator. -/
abbrev realLieAlgebra :=
  (D.rationalInvolution.baseChange ℝ).similitudeLieAlgebra

/-- The adjoint action `Ad(g) X = g X g⁻¹` of `GG(ℝ)` on `𝔤`. -/
abbrev realAdjoint : D.rationalInvolution.Points ℝ →* Module.End ℝ D.realLieAlgebra :=
  D.rationalInvolution.pointsAdjoint ℝ

/-- **The complexified Lie algebra** `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`, a complex Lie algebra. -/
abbrev complexLieAlgebra : Type w := ℂ ⊗[ℝ] D.realLieAlgebra

variable {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Kottwitz's homomorphism `h₀ : ℂ → ℝ ⊗_ℚ A` attached to the charts `C`
(`D.realPositiveKottwitzHom C`, with positive twisted involution). -/
def kottwitzRealHom : ℂ →ₐ[ℝ] ℝ ⊗[ℚ] A :=
  (D.realPositiveKottwitzHom C).val.hom

/-- `h₀` as a homomorphism `ℂˣ → GG(ℝ)`, a point of the conjugation action of `GG(ℝ)`. -/
def kottwitzConjugationHom : ConjugationHom ℂˣ (D.rationalInvolution.Points ℝ) :=
  ⟨(D.realPositiveKottwitzHom C).val.toSimilitudes⟩

/-- **`K_∞`**: the stabilizer of `h₀|ℂˣ` under conjugation, which is its centralizer in `GG(ℝ)`
(`archimedeanCentralizer_eq_centralizer`, `mem_archimedeanCentralizer_iff`). It is also the
centralizer of Kottwitz's `h = (h₀|ℂˣ)⁻¹`, which has the same image. The quotient
`(D.kottwitzConjugationHom C).Domain = GG(ℝ) ⧸ K_∞` is the conjugacy class of `h₀|ℂˣ`;
pointwise inversion identifies it `GG(ℝ)`-equivariantly with Kottwitz's `X_∞`, the conjugacy
class of `h`. -/
def archimedeanCentralizer : Subgroup (D.rationalInvolution.Points ℝ) :=
  MulAction.stabilizer (D.rationalInvolution.Points ℝ) (D.kottwitzConjugationHom C)

theorem archimedeanCentralizer_eq_centralizer :
    D.archimedeanCentralizer C =
      Subgroup.centralizer (Set.range (D.kottwitzConjugationHom C).hom) :=
  ConjugationHom.stabilizer_eq_centralizer _

/-- `g ∈ K_∞` if and only if `g` commutes with `h₀(z)` for every `z ∈ ℂ`. -/
theorem mem_archimedeanCentralizer_iff (g : D.rationalInvolution.Points ℝ) :
    g ∈ D.archimedeanCentralizer C ↔
      ∀ z : ℂ, (g.1.1 : ℝ ⊗[ℚ] A) * D.kottwitzRealHom C z =
        D.kottwitzRealHom C z * (g.1.1 : ℝ ⊗[ℚ] A) := by
  rw [archimedeanCentralizer_eq_centralizer, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg z
    by_cases hz : z = 0
    · rw [hz, _root_.map_zero, mul_zero, zero_mul]
    · have h1 := hg _ ⟨Units.mk0 z hz, rfl⟩
      have h2 := congrArg (fun x : D.rationalInvolution.Points ℝ =>
        ((x.1.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A)) h1
      exact h2.symm
  · rintro hg _ ⟨z, rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      exact (hg (z : ℂ)).symm
    · exact mul_comm _ _

/-- **`𝔨`**: the Lie algebra of `K_∞`, the elements of `𝔤` commuting with `h₀(ℂ)`. -/
def archimedeanCentralizerLie : LieSubalgebra ℝ D.realLieAlgebra where
  carrier := {X | ∀ z : ℂ, (X : ℝ ⊗[ℚ] A) * D.kottwitzRealHom C z =
    D.kottwitzRealHom C z * (X : ℝ ⊗[ℚ] A)}
  zero_mem' := by
    intro z
    change (0 : ℝ ⊗[ℚ] A) * _ = _ * 0
    rw [zero_mul, mul_zero]
  add_mem' := by
    intro X Y hX hY z
    change ((X : ℝ ⊗[ℚ] A) + Y) * _ = _ * ((X : ℝ ⊗[ℚ] A) + Y)
    rw [add_mul, mul_add, hX z, hY z]
  smul_mem' := by
    intro r X hX z
    change (r • (X : ℝ ⊗[ℚ] A)) * _ = _ * (r • (X : ℝ ⊗[ℚ] A))
    rw [smul_mul_assoc, mul_smul_comm, hX z]
  lie_mem' := by
    intro X Y hX hY z
    change ((X : ℝ ⊗[ℚ] A) * Y - Y * X) * _ = _ * ((X : ℝ ⊗[ℚ] A) * Y - Y * X)
    rw [sub_mul, mul_sub, mul_assoc, hY z, ← mul_assoc, hX z, mul_assoc (Y : ℝ ⊗[ℚ] A),
      hX z, ← mul_assoc, hY z, mul_assoc, mul_assoc]

/-- **`𝔨_ℂ`**: the complex Lie subalgebra of `𝔤_ℂ` generated by `𝔨`. -/
def complexArchimedeanCentralizerLie : LieSubalgebra ℂ D.complexLieAlgebra :=
  LieSubalgebra.lieSpan ℂ D.complexLieAlgebra
    (Set.range fun X : D.archimedeanCentralizerLie C =>
      (1 : ℂ) ⊗ₜ[ℝ] (X : D.realLieAlgebra))

/-! ### The exponential map -/

open scoped Classical in
/-- The real matrix model `D.realMatrixEquiv C` carries the involution of `ℝ ⊗_ℚ A` to the
Harris archimedean involution. -/
theorem realMatrixEquiv_involution (x : ℝ ⊗[ℚ] A) :
    D.realMatrixEquiv C (D.rationalInvolution.baseChange ℝ x) =
      harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished (D.realMatrixEquiv C x) :=
  C.realMatrixEquiv_involution D.totallyRealBasis x

/-- The exponential of `ℝ ⊗_ℚ A`, computed in the matrix model `D.realMatrixEquiv C` as the
exponential series of `∏_{τ : E → ℝ} Mₙ(ℂ)`. -/
def realExp (X : ℝ ⊗[ℚ] A) : ℝ ⊗[ℚ] A :=
  (D.realMatrixEquiv C).symm (NormedSpace.exp (D.realMatrixEquiv C X))

@[simp] theorem realMatrixEquiv_realExp (X : ℝ ⊗[ℚ] A) :
    D.realMatrixEquiv C (D.realExp C X) = NormedSpace.exp (D.realMatrixEquiv C X) := by
  rw [realExp, AlgEquiv.apply_symm_apply]

section Normed

open scoped Matrix.Norms.Operator

theorem realExp_zero : D.realExp C 0 = 1 := by
  apply (D.realMatrixEquiv C).injective
  rw [realMatrixEquiv_realExp, _root_.map_zero, NormedSpace.exp_zero, _root_.map_one]

theorem realExp_add_of_commute {X Y : ℝ ⊗[ℚ] A} (h : Commute X Y) :
    D.realExp C (X + Y) = D.realExp C X * D.realExp C Y := by
  apply (D.realMatrixEquiv C).injective
  rw [realMatrixEquiv_realExp, _root_.map_add, _root_.map_mul, realMatrixEquiv_realExp,
    realMatrixEquiv_realExp]
  exact NormedSpace.exp_add_of_commute (h.map (D.realMatrixEquiv C))

theorem realExp_neg_mul (X : ℝ ⊗[ℚ] A) : D.realExp C (-X) * D.realExp C X = 1 := by
  rw [← realExp_add_of_commute D C (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    realExp_zero]

theorem realExp_mul_neg (X : ℝ ⊗[ℚ] A) : D.realExp C X * D.realExp C (-X) = 1 := by
  rw [← realExp_add_of_commute D C (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    realExp_zero]

theorem realExp_algebraMap (c : ℝ) :
    D.realExp C (algebraMap ℝ (ℝ ⊗[ℚ] A) c) = algebraMap ℝ (ℝ ⊗[ℚ] A) (Real.exp c) := by
  apply (D.realMatrixEquiv C).injective
  rw [realMatrixEquiv_realExp, AlgEquiv.commutes, AlgEquiv.commutes, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.algebraMap_exp_comm c).symm

theorem realExp_involution (X : ℝ ⊗[ℚ] A) :
    D.rationalInvolution.baseChange ℝ (D.realExp C X) =
      D.realExp C (D.rationalInvolution.baseChange ℝ X) := by
  apply (D.realMatrixEquiv C).injective
  rw [realMatrixEquiv_involution, realMatrixEquiv_realExp, realMatrixEquiv_realExp,
    realMatrixEquiv_involution]
  exact AlgebraInvolution.apply_exp _ _

theorem commute_realExp {X Y : ℝ ⊗[ℚ] A} (h : Commute X Y) : Commute (D.realExp C X) Y := by
  have h' : Commute (NormedSpace.exp (D.realMatrixEquiv C X)) (D.realMatrixEquiv C Y) :=
    (h.map (D.realMatrixEquiv C)).exp_left
  unfold Commute SemiconjBy at h' ⊢
  apply (D.realMatrixEquiv C).injective
  rw [_root_.map_mul, _root_.map_mul, realMatrixEquiv_realExp]
  exact h'

theorem realExp_units_conj (u : (ℝ ⊗[ℚ] A)ˣ) (X : ℝ ⊗[ℚ] A) :
    D.realExp C ((u : ℝ ⊗[ℚ] A) * X * ((u⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A)) =
      (u : ℝ ⊗[ℚ] A) * D.realExp C X * ((u⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) := by
  apply (D.realMatrixEquiv C).injective
  rw [realMatrixEquiv_realExp, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul,
    realMatrixEquiv_realExp]
  exact NormedSpace.exp_units_conj (Units.map (D.realMatrixEquiv C).toMonoidHom u)
    (D.realMatrixEquiv C X)

/-- The one-parameter group `t ↦ exp(tX)` has derivative `X` at `0`: for every real linear
functional `ℓ` on `ℝ ⊗_ℚ A`, `t ↦ ℓ(exp(tX))` has derivative `ℓ(X)` at `0`. -/
theorem hasDerivAt_realExp_smul (X : ℝ ⊗[ℚ] A) (ℓ : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => ℓ (D.realExp C (t • X))) (ℓ X) 0 := by
  let e := D.realMatrixEquiv C
  let ℓ' : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (ℓ ∘ₗ e.symm.toLinearEquiv.toLinearMap)
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (e X) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
  have h2 := ℓ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  convert h2 using 1
  · funext t
    change ℓ (e.symm (NormedSpace.exp (e (t • X)))) = ℓ (e.symm (NormedSpace.exp (t • e X)))
    rw [_root_.map_smul]
  · change ℓ X = ℓ (e.symm (e X))
    rw [AlgEquiv.symm_apply_apply]

end Normed

/-! ### The exponential map into `GG(ℝ)` -/

omit [IsScalarTower E K A] in
/-- An element `X ∈ 𝔤` commutes with its image `X* = c - X` under the involution. -/
theorem commute_involution_of_mem_realLieAlgebra (X : D.realLieAlgebra) :
    Commute (X : ℝ ⊗[ℚ] A) (D.rationalInvolution.baseChange ℝ X) := by
  rw [AlgebraInvolution.apply_eq_sub_of_add_eq _ (AlgebraInvolution.add_apply_eq_lieScalar X.2)]
  exact (Commute.sub_right (Algebra.commutes _ _).symm (Commute.refl _))

/-- `exp(X) exp(X)* = e^c · 1` for `X ∈ 𝔤` with `X + X* = c · 1`. -/
theorem realExp_mul_involution (X : D.realLieAlgebra) :
    D.realExp C X * D.rationalInvolution.baseChange ℝ (D.realExp C X) =
      algebraMap ℝ (ℝ ⊗[ℚ] A) (Real.exp (AlgebraInvolution.lieScalar X.2)) := by
  rw [realExp_involution, ← realExp_add_of_commute D C (D.commute_involution_of_mem_realLieAlgebra X),
    AlgebraInvolution.add_apply_eq_lieScalar X.2, realExp_algebraMap]

/-- **The exponential map** `exp : 𝔤 → GG(ℝ)`, `X ↦ exp(X)` with multiplier `e^c`, where
`X + X* = c · 1`. -/
def pointsExp (X : D.realLieAlgebra) : D.rationalInvolution.Points ℝ :=
  ⟨(⟨D.realExp C X, D.realExp C (-X), D.realExp_mul_neg C X, D.realExp_neg_mul C X⟩,
      ⟨Real.exp (AlgebraInvolution.lieScalar X.2), Real.exp (-AlgebraInvolution.lieScalar X.2),
        by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero],
        by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]⟩),
    ((D.rationalInvolution.baseChange ℝ).mem_similitudes_iff _).mpr
      (D.realExp_mul_involution C X)⟩

@[simp] theorem pointsExp_coe (X : D.realLieAlgebra) :
    ((D.pointsExp C X).1.1 : ℝ ⊗[ℚ] A) = D.realExp C X :=
  rfl

/-- `exp(X) ∈ K_∞` for `X ∈ 𝔨`. -/
theorem pointsExp_mem_archimedeanCentralizer {X : D.realLieAlgebra}
    (hX : X ∈ D.archimedeanCentralizerLie C) :
    D.pointsExp C X ∈ D.archimedeanCentralizer C := by
  rw [mem_archimedeanCentralizer_iff]
  intro z
  exact D.commute_realExp C (hX z)

/-- `exp(Ad(g) X) = g exp(X) g⁻¹` in `ℝ ⊗_ℚ A`. -/
theorem realExp_realAdjoint (g : D.rationalInvolution.Points ℝ) (X : D.realLieAlgebra) :
    D.realExp C ((D.realAdjoint g X : D.realLieAlgebra) : ℝ ⊗[ℚ] A) =
      (g.1.1 : ℝ ⊗[ℚ] A) * D.realExp C X * ((g.1.1⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) :=
  D.realExp_units_conj C g.1.1 X

end CentralSimpleUnitaryData

end Langlands.Shimura
