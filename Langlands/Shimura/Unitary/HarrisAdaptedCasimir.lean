import Langlands.Shimura.Unitary.SimilitudeStabilizerChart
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair
import Langlands.Geometry.Manifold.AdaptedCasimirAssembly

/-! # A signed Casimir in the Harris real chart -/

noncomputable section

open NumberField _root_.Algebra Matrix
open scoped Classical TensorProduct Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "Emb" => (E →+* ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Mats" => (Emb → Mat)
local notation "e" => D.realMatrixEquiv C
local notation "d₀" => C.distinguished
local notation "σ₀" => D.rationalInvolution.baseChange ℝ
set_option quotPrecheck false in
local notation "J(" v ")" => signatureMatrix n (if v = d₀ then n - 1 else n)

private theorem conjTranspose_realScalar (a : ℝ) :
    (algebraMap ℝ Mat a)ᴴ = algebraMap ℝ Mat a := by
  rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_one]

private theorem matrixLieEquation (X : D.realLieAlgebra) (v : Emb) :
    e X v + J(v) * (e X v)ᴴ * J(v) =
      algebraMap ℝ Mat ((σ₀).lieMultiplier D.injective_algebraMap_real X) := by
  have h := congrArg e ((σ₀).add_apply_eq_lieMultiplier D.injective_algebraMap_real X)
  rw [map_add (e), D.realMatrixEquiv_involution C, (e).commutes] at h
  exact congrFun h v

private theorem matrixLieEquation_conjTranspose (X : D.realLieAlgebra) (v : Emb) :
    (e X v)ᴴ + J(v) * e X v * J(v) =
      algebraMap ℝ Mat ((σ₀).lieMultiplier D.injective_algebraMap_real X) := by
  have hJ : (J(v))ᴴ = J(v) := signatureMatrix_star n _
  have h := congrArg Matrix.conjTranspose (matrixLieEquation D C X v)
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hJ, conjTranspose_realScalar, mul_assoc] using h

/-- Ordinary conjugate transpose in every real matrix factor preserves the Harris
real Lie algebra. -/
def realLieMatrixAdjoint : D.realLieAlgebra →ₗ[ℝ] D.realLieAlgebra where
  toFun X := ⟨(e).symm (fun v => (e X v)ᴴ), by
    let Y := (e).symm (fun v => (e X v)ᴴ)
    refine ⟨(σ₀).lieMultiplier D.injective_algebraMap_real X, ?_⟩
    change Y + σ₀ Y = _
    apply (e).injective
    rw [map_add (e), D.realMatrixEquiv_involution C, (e).apply_symm_apply, (e).commutes]
    funext v
    change (e X v)ᴴ + J(v) * ((e X v)ᴴ)ᴴ * J(v) = _
    rw [Matrix.conjTranspose_conjTranspose]
    exact matrixLieEquation_conjTranspose D C X v⟩
  map_add' X Y := by
    apply Subtype.ext
    change (e).symm (fun v => (e ((X : ℝ ⊗[ℚ] A) + Y) v)ᴴ) =
      (e).symm (fun v => (e X v)ᴴ) + (e).symm (fun v => (e Y v)ᴴ)
    rw [← map_add (e).symm]
    congr 1
    funext v
    rw [map_add (e), Pi.add_apply, Matrix.conjTranspose_add, Pi.add_apply]
  map_smul' t X := by
    apply Subtype.ext
    change (e).symm (fun v => (e (t • (X : ℝ ⊗[ℚ] A)) v)ᴴ) =
      t • (e).symm (fun v => (e X v)ᴴ)
    have h1 : t • (e).symm (fun v => (e X v)ᴴ) = (e).symm (t • fun v => (e X v)ᴴ) :=
      ((e).symm.toLinearEquiv.map_smul t _).symm
    have h2 : e (t • (X : ℝ ⊗[ℚ] A)) = t • e X :=
      (e).toLinearEquiv.map_smul t (X : ℝ ⊗[ℚ] A)
    rw [h1, h2]
    congr 1
    funext v
    simp only [Pi.smul_apply, Matrix.conjTranspose_smul, star_trivial]

@[simp] theorem realMatrixEquiv_realLieMatrixAdjoint (X : D.realLieAlgebra) (v : Emb) :
    e (D.realLieMatrixAdjoint C X) v = (e X v)ᴴ :=
  congrFun ((e).apply_symm_apply (fun w => (e X w)ᴴ)) v

private theorem matrixLie_commutes_signature_of_adjoint_eq_neg (X : D.realLieAlgebra)
    (hX : D.realLieMatrixAdjoint C X = -X) (v : Emb) :
    Commute (e X v) J(v) := by
  have hs : (e X v)ᴴ = -(e X v) := by
    rw [← realMatrixEquiv_realLieMatrixAdjoint D C, hX]
    change e (-(X : ℝ ⊗[ℚ] A)) v = _
    rw [map_neg, Pi.neg_apply]
  have h := matrixLieEquation D C X v
  have h' := matrixLieEquation_conjTranspose D C X v
  rw [hs, mul_neg, neg_mul, ← sub_eq_add_neg] at h
  rw [hs, neg_add_eq_sub] at h'
  have hz : (2 : ℝ) • (e X v - J(v) * e X v * J(v)) = 0 := by
    have h2 : (2 : ℝ) • (e X v - J(v) * e X v * J(v)) =
        (e X v - J(v) * e X v * J(v)) - (J(v) * e X v * J(v) - e X v) := by
      rw [two_smul]
      abel
    rw [h2, h, h', sub_self]
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left two_ne_zero)
  have hJ := signatureMatrix_sq n (if v = d₀ then n - 1 else n)
  change e X v * J(v) = J(v) * e X v
  calc
    e X v * J(v) = (J(v) * e X v * J(v)) * J(v) := congrArg (· * J(v)) he
    _ = J(v) * e X v := by rw [mul_assoc, hJ, mul_one]

private theorem correctedComplexHom_eq_signature (n r : ℕ) (z : ℂ) :
    correctedComplexHom n r z =
      (z.re : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        ((z.im : ℂ) * Complex.I) • signatureMatrix n r := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [correctedComplexHom_apply, signatureMatrix, Matrix.diagonal_apply_eq,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    split_ifs <;> apply Complex.ext <;> simp
  · simp [correctedComplexHom_apply, signatureMatrix, Matrix.one_apply_ne hij,
      Matrix.diagonal_apply_ne _ hij]

/-- A real Lie vector that is skew for the ordinary matrix adjoint belongs to
the Lie algebra of the archimedean stabilizer. -/
theorem mem_archimedeanCentralizerLie_of_matrixAdjoint_eq_neg (X : D.realLieAlgebra)
    (hX : D.realLieMatrixAdjoint C X = -X) :
    X ∈ D.archimedeanCentralizerLie C := by
  intro z
  apply (e).injective
  rw [map_mul (e), map_mul (e), D.realMatrixEquiv_kottwitzRealHom C]
  funext v
  change e X v * correctedComplexHom n (if v = d₀ then n - 1 else n) (star z) =
    correctedComplexHom n (if v = d₀ then n - 1 else n) (star z) * e X v
  rw [correctedComplexHom_eq_signature, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    (matrixLie_commutes_signature_of_adjoint_eq_neg D C X hX v).eq]

private def realMatrixTraceForm : LinearMap.BilinForm ℝ D.realLieAlgebra :=
  LinearMap.mk₂ ℝ (fun X Y => ∑ v : Emb, (Matrix.trace (e X v * e Y v)).re)
    (by intro X Y Z; simp [add_mul, Finset.sum_add_distrib])
    (by intro t X Y; simp [Finset.mul_sum])
    (by intro X Y Z; simp [mul_add, Finset.sum_add_distrib])
    (by intro t X Y; simp [Finset.mul_sum])

/-- An elliptic sum of real basis squares differs from an element of the centre
of the complex enveloping algebra by twice the sum of its compact squares. -/
theorem exists_harrisAdaptedCasimir [Module.Finite ℚ A] :
    ∃ (m : ℕ) (X : Fin m → D.realLieAlgebra) (J : Finset (Fin m)),
      Submodule.span ℝ (Set.range X) = ⊤ ∧ (∀ j ∈ J, X j ∈ D.archimedeanCentralizerLie C) ∧
      (∑ i, UniversalEnvelopingAlgebra.ι ℂ (L := D.complexLieAlgebra) ((1 : ℂ) ⊗ₜ[ℝ] X i) ^ 2 -
        (2 : ℂ) • ∑ j ∈ J, UniversalEnvelopingAlgebra.ι ℂ (L := D.complexLieAlgebra)
          ((1 : ℂ) ⊗ₜ[ℝ] X j) ^ 2) ∈
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) := by
  let B := realMatrixTraceForm D C
  let s := D.realLieMatrixAdjoint C
  let : FiniteDimensional ℝ D.realLieAlgebra :=
    Module.Finite.of_injective
      ({ toFun := Subtype.val
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : D.realLieAlgebra →ₗ[ℝ] ℝ ⊗[ℚ] A)
      Subtype.val_injective
  have hsymm (x y : D.realLieAlgebra) : B x y = B y x := by
    exact Finset.sum_congr rfl fun v _ => congrArg Complex.re (Matrix.trace_mul_comm _ _)
  have hInv (x y z : D.realLieAlgebra) : B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
    apply Finset.sum_congr rfl
    intro v _
    change (Matrix.trace (e ((x : ℝ ⊗[ℚ] A) * y - y * x) v * e z v)).re =
      (Matrix.trace (e x v * e ((y : ℝ ⊗[ℚ] A) * z - z * y) v)).re
    simp only [map_sub (e), map_mul (e), Pi.mul_apply, Pi.sub_apply, sub_mul, mul_sub,
      Matrix.trace_sub, mul_assoc]
    rw [Matrix.trace_mul_comm (e y v), mul_assoc]
  have hs (x : D.realLieAlgebra) : s (s x) = x := by
    apply Subtype.ext
    apply (e).injective
    funext v
    simp [s]
  have hBs (x y : D.realLieAlgebra) : B (s x) (s y) = B x y := by
    apply Finset.sum_congr rfl
    intro v _
    change (Matrix.trace (e (s x) v * e (s y) v)).re =
      (Matrix.trace (e x v * e y v)).re
    simp only [s, realMatrixEquiv_realLieMatrixAdjoint, ← Matrix.conjTranspose_mul,
      Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [Matrix.trace_mul_comm]
  have hpos (x : D.realLieAlgebra) (hx : x ≠ 0) : 0 < B x (s x) := by
    have hne : ∃ v, e x v ≠ 0 := by
      by_contra! h
      apply hx
      apply Subtype.ext
      apply (e).injective
      funext v
      change e x v = e (0 : ℝ ⊗[ℚ] A) v
      rw [h v, map_zero, Pi.zero_apply]
    obtain ⟨v, hv⟩ := hne
    refine Finset.sum_pos' (fun w _ => ?_) ⟨v, Finset.mem_univ _, ?_⟩
    · change 0 ≤ (Matrix.trace (e x w * e (s x) w)).re
      rw [show e (s x) w = (e x w)ᴴ from D.realMatrixEquiv_realLieMatrixAdjoint C x w]
      change 0 ≤ RCLike.re (Matrix.trace (e x w * (e x w)ᴴ))
      rw [Langlands.Geometry.Manifold.AdaptedCasimirAssembly.re_trace_mul_conjTranspose]
      positivity
    · change 0 < (Matrix.trace (e x v * e (s x) v)).re
      rw [show e (s x) v = (e x v)ᴴ from D.realMatrixEquiv_realLieMatrixAdjoint C x v]
      exact Langlands.Geometry.Manifold.AdaptedCasimirAssembly.re_trace_mul_conjTranspose_pos _ hv
  obtain ⟨m, X, J, hspan, hcompact, hcenter⟩ :=
    Langlands.Algebra.SignedCartanCasimir.exists_signed_casimir B hsymm hInv s hs hBs hpos
  exact ⟨m, X, J, hspan, fun i hi =>
    D.mem_archimedeanCentralizerLie_of_matrixAdjoint_eq_neg C (X i) (hcompact i hi), hcenter⟩

end Langlands.Shimura.CentralSimpleUnitaryData
