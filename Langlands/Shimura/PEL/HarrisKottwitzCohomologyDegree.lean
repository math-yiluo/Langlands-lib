import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.RealReflex
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The degree bound for Harris relative Lie algebra cohomology -/

noncomputable section

open Algebra NumberField Module Langlands.Archimedean
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

private theorem alternating_eq_zero_of_finrank_quotient_lt
    {L V : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup V] [Module ℂ V] (k : Submodule ℂ L) {q : ℕ}
    (f : L [⋀^Fin q]→ₗ[ℂ] V)
    (hhor : ∀ (x : Fin q → L) (i : Fin q), x i ∈ k → f x = 0)
    (hdeg : finrank ℂ (L ⧸ k) < q) : f = 0 := by
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl k
  let b := Module.finBasis ℂ p
  have hdim : finrank ℂ p < q := by
    rw [← (Submodule.quotientEquivOfIsCompl k p hp).finrank_eq]
    exact hdeg
  have hrestrict : f.compLinearMap p.subtype = 0 := by
    apply b.ext_alternating
    intro j hj
    have hcard := Fintype.card_le_of_injective j hj
    simp only [Fintype.card_fin] at hcard
    exact (Nat.not_lt_of_ge hcard hdim).elim
  ext x
  let xk : Fin q → L := fun i => k.projection p hp (x i)
  let xp : Fin q → p := fun i => p.projectionOnto k hp.symm (x i)
  let y : Fin q → L := fun i => xp i
  have hx : xk + y = x := funext fun i => Submodule.projection_add_projection_eq_self hp (x i)
  have hy : f y = 0 := by
    change f.compLinearMap p.subtype xp = 0
    rw [hrestrict, AlternatingMap.zero_apply]
  change f x = 0
  rw [← hx, f.map_add_univ]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    apply hhor _ i
    rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact (k.projectionOnto p hp (x i)).property
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.piecewise_empty]
    exact hy

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "B" => ℝ ⊗[ℚ] A

attribute [local instance 100] LieRing.ofAssociativeRing

private def negativeIndex : Fin n := ⟨n - 1, by have := C.rank_gt_one; omega⟩

private def distinguishedColumn : D.realLieAlgebra →ₗ[ℝ] (Fin (n - 1) → ℂ) where
  toFun X i := D.realMatrixEquiv C (X : B) C.distinguished
    (Fin.castLE (Nat.sub_le n 1) i) (negativeIndex D C)
  map_add' X Y := by
    funext i
    change D.realMatrixEquiv C ((X : B) + Y) _ _ _ = _
    rw [map_add]
    rfl
  map_smul' c X := by
    funext i
    change D.realMatrixEquiv C (c • (X : B)) _ _ _ = _
    rw [map_smul]
    rfl

private theorem ker_distinguishedColumn_le (X : D.realLieAlgebra)
    (hX : distinguishedColumn D C X = 0) : X ∈ D.archimedeanCentralizerLie C := by
  let x := D.realMatrixEquiv C (X : B) C.distinguished
  have hcolumn (i j : Fin n) (hi : i.val < n - 1) (hj : ¬ j.val < n - 1) : x i j = 0 := by
    have he : j = negativeIndex D C := Fin.ext (by
      have := j.isLt
      have := C.rank_gt_one
      change j.val = n - 1
      omega)
    subst j
    exact congrFun hX (⟨i.val, hi⟩ : Fin (n - 1))
  obtain ⟨r, hr⟩ := X.property
  let J := signatureMatrix n (n - 1)
  have hrel : x + J * star x * J = algebraMap ℝ M r := by
    have h := congrArg (fun y : B => D.realMatrixEquiv C y C.distinguished) hr
    simp only [map_add, Pi.add_apply, D.realMatrixEquiv_involution, AlgEquiv.commutes,
      Pi.algebraMap_apply] at h
    change x + signatureAdjoint n (if C.distinguished = C.distinguished then n - 1 else n) x = _ at h
    rw [if_pos rfl] at h
    exact h
  have hrow (i j : Fin n) (hi : ¬ i.val < n - 1) (hj : j.val < n - 1) : x i j = 0 := by
    have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
    have he := congrArg (fun m : M => m i j) hrel
    simpa [J, signatureMatrix, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.star_apply, Matrix.algebraMap_matrix_apply, hne, hi, hj, hcolumn j i hj hi] using he
  have hmodel (z : ℂ) (τ : E →+* ℝ) :
      D.realMatrixEquiv C (D.kottwitzRealHom C z) τ =
        correctedComplexHom n (if τ = C.distinguished then n - 1 else n) (star z) := by
    exact congrArg (fun f : ℂ →ₐ[ℝ] ((E →+* ℝ) → M) => f z τ)
      (C.realPositiveKottwitzHom_matrix D.totallyRealBasis)
  change ∀ z : ℂ, (X : B) * D.kottwitzRealHom C z = D.kottwitzRealHom C z * (X : B)
  intro z
  apply (D.realMatrixEquiv C).injective
  rw [map_mul, map_mul]
  funext τ
  simp only [Pi.mul_apply, hmodel]
  by_cases hτ : τ = C.distinguished
  · subst τ
    rw [if_pos rfl, correctedComplexHom_apply]
    ext i j
    change (x * Matrix.diagonal (fun a : Fin n => if a.val < n - 1 then star (star z) else star z)) i j =
      (Matrix.diagonal (fun a : Fin n => if a.val < n - 1 then star (star z) else star z) * x) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp [hi, hj, mul_comm]
    · simp [hi, hj, hcolumn i j hi hj]
    · simp [hi, hj, hrow i j hi hj]
    · simp [hi, hj, mul_comm]
  · rw [if_neg hτ, correctedComplexHom_apply]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [i.isLt, j.isLt, mul_comm]

/-- The off-block column at the distinguished place bounds the dimension of
`𝔤_ℂ / 𝔨_ℂ` by the real dimension of the Harris domain. -/
theorem finrank_archimedeanTangent_le :
    finrank ℂ (D.complexLieAlgebra ⧸ (D.complexArchimedeanCentralizerLie C).toSubmodule) ≤
      2 * (n - 1) := by
  let S := LinearMap.ker (distinguishedColumn D C)
  let K := (D.complexArchimedeanCentralizerLie C).toSubmodule
  let Q := D.realLieAlgebra ⧸ S
  let V := D.complexLieAlgebra ⧸ K
  let j : D.realLieAlgebra →ₗ[ℝ] V :=
    (K.mkQ.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ D.realLieAlgebra 1)
  have hj : S ≤ LinearMap.ker j := by
    intro X hX
    have hk : X ∈ D.archimedeanCentralizerLie C := ker_distinguishedColumn_le D C X hX
    change K.mkQ ((1 : ℂ) ⊗ₜ[ℝ] X) = 0
    exact (Submodule.Quotient.mk_eq_zero K).2
      (LieSubalgebra.subset_lieSpan ⟨⟨X, hk⟩, rfl⟩)
  let q : Q →ₗ[ℝ] V := S.liftQ j hj
  let P : ℂ ⊗[ℝ] Q →ₗ[ℂ] V :=
    TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight q)
  have hP : Function.Surjective P := by
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      refine ⟨z ⊗ₜ[ℝ] S.mkQ X, ?_⟩
      change z • j X = _
      change z • K.mkQ ((1 : ℂ) ⊗ₜ[ℝ] X) = K.mkQ (z ⊗ₜ[ℝ] X)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx', hy', map_add]⟩
  let e := (distinguishedColumn D C).quotKerEquivRange
  let : FiniteDimensional ℝ Q := Module.Finite.of_injective e.toLinearMap e.injective
  let L : Q →ₗ[ℝ] (Fin (n - 1) → ℂ) :=
    (LinearMap.range (distinguishedColumn D C)).subtype.comp e.toLinearMap
  change finrank ℂ V ≤ _
  calc
    finrank ℂ V ≤ finrank ℂ (ℂ ⊗[ℝ] Q) := LinearMap.finrank_le_finrank_of_surjective hP
    _ = finrank ℝ Q := Module.finrank_baseChange
    _ ≤ finrank ℝ (Fin (n - 1) → ℂ) :=
      LinearMap.finrank_le_finrank_of_injective (f := L)
        ((LinearMap.range (distinguishedColumn D C)).injective_subtype.comp e.injective)
    _ = 2 * (n - 1) := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex, Nat.mul_comm]

/-- All cochains for the Harris pair vanish above the dimension bound for its tangent quotient. -/
theorem subsingleton_cochains_of_degree {V : Type*} [AddCommGroup V] [Module ℂ V]
    (α : Representation ℂ (D.archimedeanCentralizer C) V)
    (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ} (hq : 2 * (n - 1) < q) :
    Subsingleton ((D.archimedeanPair C).cochains α π q) := by
  let : Module.Finite ℚ A := D.finite_rat
  letI : LieRing B := LieRing.ofAssociativeRing
  let : FiniteDimensional ℝ D.realLieAlgebra :=
    inferInstanceAs (FiniteDimensional ℝ D.realLieAlgebra.toSubmodule)
  let pair := D.archimedeanPair C
  exact ⟨fun x y => by
    have hz (z : pair.cochains α π q) : z.val = 0 :=
      alternating_eq_zero_of_finrank_quotient_lt pair.kAlgebra.toSubmodule z.val
        (fun v i hi => z.property.1.1 v i hi)
        ((finrank_archimedeanTangent_le D C).trans_lt hq)
    exact Subtype.ext ((hz x).trans (hz y).symm)⟩

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The Harris relative cohomology vanishes above the degree range of the
Euler–Poincaré characteristic, for all algebraic coefficient actions. -/
theorem subsingleton_relativeCohomology_of_degree (P : RealRepresentation.{u,v,w,h} D C)
    {q : ℕ} (hq : 2 * (n - 1) < q) : Subsingleton (relativeCohomology D C ρ P q) := by
  let pair := D.archimedeanPair C
  let α := P.compactAction.tprod (D.coefficientKRepresentation C ρ)
  let π := lieTensorRepresentation P.lie (D.coefficientLie ρ)
  let : Subsingleton (pair.cochains α π q) := subsingleton_cochains_of_degree D C α π hq
  let : Subsingleton (pair.cocycles α π q) :=
    (Submodule.inclusion_injective (show pair.cocycles α π q ≤ pair.cochains α π q from
      inf_le_left)).subsingleton
  change Subsingleton (pair.cohomology α π q)
  infer_instance

/-- The tangent quotient bounds the degrees of the Harris relative cohomology. -/
def HarrisKottwitzCohomologyDegreeStatement : Prop :=
  finrank ℂ (D.complexLieAlgebra ⧸ (D.complexArchimedeanCentralizerLie C).toSubmodule) ≤
      2 * (n - 1) ∧
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (q : ℕ), 2 * (n - 1) < q →
      Subsingleton (relativeCohomology D C ρ P q)

theorem harrisKottwitzCohomologyDegree : HarrisKottwitzCohomologyDegreeStatement.{u,v,w,a,h} D C ρ :=
  ⟨finrank_archimedeanTangent_le D C, fun P _ hq =>
    subsingleton_relativeCohomology_of_degree D C ρ P hq⟩

end Langlands.Shimura.KottwitzReal
