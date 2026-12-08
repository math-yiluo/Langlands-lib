import Langlands.LinearAlgebra.TriangularUnitary
import Langlands.Representation.Archimedean.GeneralLinear
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Smooth local Iwasawa factorization in `GL_N(ℝ)` and `GL_N(ℂ)`

Every invertible matrix `y` near a given invertible matrix `g₀` is a product `y = p(y) κ(y)` of
an upper triangular matrix and a unitary matrix, with `p` and `κ` smooth at `g₀`. See the
paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Topology
open NormedSpace

namespace Langlands.NormalizedIntertwining.Archimedean

namespace LocalIwasawa

variable {F : Type} [RCLike F] {N : ℕ}

/-- The skew-Hermitian component of a matrix in the decomposition
`𝔤𝔩_N(F) = 𝔟 ⊕ 𝔨` (upper triangular matrices with real diagonal, plus skew-Hermitian
matrices): the strictly lower part `L` of `X`, minus `L*`, plus `i Im(X_jj)` on the diagonal. -/
def skewPart (X : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j =>
    if j < i then X i j
    else if i < j then -star (X j i)
    else RCLike.I * ((RCLike.im (X i i) : ℝ) : F)

/-- The upper triangular component `X - skewPart X`. -/
def upperPart (X : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  X - skewPart X

theorem skewPart_add (X Y : Matrix (Fin N) (Fin N) F) :
    skewPart (X + Y) = skewPart X + skewPart Y := by
  ext i j
  simp only [skewPart, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp [star_add, map_add, mul_add]
  abel

theorem skewPart_smul (r : ℝ) (X : Matrix (Fin N) (Fin N) F) :
    skewPart (r • X) = r • skewPart X := by
  ext i j
  simp only [skewPart, Matrix.of_apply, Matrix.smul_apply]
  split_ifs
  · rfl
  · rw [star_smul, smul_neg]
    simp
  · simp only [RCLike.real_smul_eq_coe_mul, RCLike.im_ofReal_mul]
    push_cast
    ring

/-- `skewPart` as a real linear map. -/
def skewPartLinear : Matrix (Fin N) (Fin N) F →ₗ[ℝ] Matrix (Fin N) (Fin N) F where
  toFun := skewPart
  map_add' := skewPart_add
  map_smul' := skewPart_smul

/-- `skewPart` as a continuous real linear map. -/
def skewPartCLM : Matrix (Fin N) (Fin N) F →L[ℝ] Matrix (Fin N) (Fin N) F :=
  LinearMap.toContinuousLinearMap skewPartLinear

/-- `upperPart` as a continuous real linear map. -/
def upperPartCLM : Matrix (Fin N) (Fin N) F →L[ℝ] Matrix (Fin N) (Fin N) F :=
  ContinuousLinearMap.id ℝ _ - skewPartCLM

@[simp]
theorem skewPartCLM_apply (X : Matrix (Fin N) (Fin N) F) : skewPartCLM X = skewPart X := rfl

@[simp]
theorem upperPartCLM_apply (X : Matrix (Fin N) (Fin N) F) : upperPartCLM X = upperPart X := rfl

theorem skewPart_zero : skewPart (0 : Matrix (Fin N) (Fin N) F) = 0 := by
  simpa using skewPart_smul (0 : ℝ) (0 : Matrix (Fin N) (Fin N) F)

theorem upperPart_zero : upperPart (0 : Matrix (Fin N) (Fin N) F) = 0 := by
  simp [upperPart, skewPart_zero]

theorem star_skewPart (X : Matrix (Fin N) (Fin N) F) : star (skewPart X) = -skewPart X := by
  ext i j
  rw [Matrix.star_apply, Matrix.neg_apply]
  simp only [skewPart, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp only [lt_irrefl, ite_false, star_mul', RCLike.star_def, RCLike.conj_I, RCLike.conj_ofReal]
    ring
  · simp [h, not_lt.mpr h.le]

theorem upperPart_isUpperTriangular (X : Matrix (Fin N) (Fin N) F) :
    (upperPart X).IsUpperTriangular := by
  intro i j hij
  simp only [id] at hij
  simp [upperPart, skewPart, hij]

/-- The exponential of a skew-Hermitian matrix is unitary. -/
theorem exp_skewPart_mem (X : Matrix (Fin N) (Fin N) F) :
    exp (skewPart X) ∈ Matrix.unitaryGroup (Fin N) F := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    ← Matrix.star_eq_conjTranspose, star_skewPart, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

/-- The map `X ↦ (1 + upperPart X) exp(skewPart X)`, a local diffeomorphism at `0`. -/
def chartMap (X : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  (1 + upperPart X) * exp (skewPart X)

theorem chartMap_zero : chartMap (0 : Matrix (Fin N) (Fin N) F) = 1 := by
  simp [chartMap, upperPart_zero, skewPart_zero]

theorem contDiff_chartMap : ContDiff ℝ ∞ (chartMap (F := F) (N := N)) := by
  have h1 : ContDiff ℝ ∞ fun X : Matrix (Fin N) (Fin N) F => 1 + upperPartCLM X :=
    contDiff_const.add (upperPartCLM (F := F) (N := N)).contDiff
  have h2 : ContDiff ℝ ∞ fun X : Matrix (Fin N) (Fin N) F => exp (skewPart X) := by
    rw [contDiff_iff_contDiffAt]
    intro X
    exact (exp_analytic (𝕂 := ℝ) (skewPart X)).contDiffAt.comp X
      (skewPartCLM (F := F) (N := N)).contDiff.contDiffAt
  exact h1.mul h2

theorem hasFDerivAt_chartMap :
    HasFDerivAt (chartMap (F := F) (N := N))
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin N) (Fin N) F) :
        Matrix (Fin N) (Fin N) F →L[ℝ] Matrix (Fin N) (Fin N) F)) 0 := by
  have h1 : HasFDerivAt (fun X : Matrix (Fin N) (Fin N) F => 1 + upperPart X) upperPartCLM 0 :=
    upperPartCLM.hasFDerivAt.const_add (1 : Matrix (Fin N) (Fin N) F)
  have h2 : HasFDerivAt (fun X : Matrix (Fin N) (Fin N) F => exp (skewPart X))
      ((1 : Matrix (Fin N) (Fin N) F →L[ℝ] Matrix (Fin N) (Fin N) F).comp skewPartCLM) 0 := by
    have he : HasFDerivAt (exp : Matrix (Fin N) (Fin N) F → Matrix (Fin N) (Fin N) F)
        (1 : Matrix (Fin N) (Fin N) F →L[ℝ] Matrix (Fin N) (Fin N) F) (skewPartCLM 0) := by
      rw [skewPartCLM_apply, skewPart_zero]
      exact hasFDerivAt_exp_zero
    exact he.comp 0 (skewPartCLM (F := F) (N := N)).hasFDerivAt
  refine HasFDerivAt.congr_fderiv (h1.mul' h2) ?_
  ext1 X
  change (1 + upperPart 0) * skewPart X + upperPart X * exp (skewPart 0) = X
  simp [skewPart_zero, upperPart]

end LocalIwasawa

open LocalIwasawa

variable {F : Type} [RCLike F] {N : ℕ}

/-- **Smooth local Iwasawa factorization.** Near every invertible matrix `g₀`, an invertible
matrix `y` is `p(y) κ(y)` with `p(y)` upper triangular and `κ(y)` unitary, where `p` and `κ`
are smooth at `g₀`. -/
theorem exists_local_iwasawa {g₀ : Matrix (Fin N) (Fin N) F} (hg₀ : IsUnit g₀) :
    ∃ p κ : Matrix (Fin N) (Fin N) F → Matrix (Fin N) (Fin N) F,
      ContDiffAt ℝ ∞ p g₀ ∧ ContDiffAt ℝ ∞ κ g₀ ∧
      ∀ᶠ y in 𝓝 g₀, (p y).IsUpperTriangular ∧ κ y ∈ Matrix.unitaryGroup (Fin N) F ∧
        y = p y * κ y := by
  obtain ⟨b₀, u₀, hb₀, hb₀u, hu₀, hg⟩ :=
    Langlands.LinearAlgebra.TriangularUnitary.exists_upperTriangular_mul_unitary g₀ hg₀
  have hΦ : ContDiffAt ℝ ∞ (chartMap (F := F) (N := N)) 0 := contDiff_chartMap.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hΦ.toOpenPartialHomeomorph chartMap hasFDerivAt_chartMap hn with he
  set ψ := hΦ.localInverse hasFDerivAt_chartMap hn with hψ
  have hψe : ψ = e.symm := rfl
  have hψc : ContDiffAt ℝ ∞ ψ 1 := by
    have := hΦ.to_localInverse hasFDerivAt_chartMap hn
    rwa [chartMap_zero] at this
  have htarget : (1 : Matrix (Fin N) (Fin N) F) ∈ e.target := by
    have := hΦ.image_mem_toOpenPartialHomeomorph_target hasFDerivAt_chartMap hn
    rwa [chartMap_zero] at this
  -- translation `h y = b₀⁻¹ y u₀*`, with `h g₀ = 1`
  let h : Matrix (Fin N) (Fin N) F → Matrix (Fin N) (Fin N) F := fun y => b₀⁻¹ * y * star u₀
  have hu₀' : u₀ * star u₀ = 1 := Matrix.mem_unitaryGroup_iff.mp hu₀
  have hb₀' : b₀⁻¹ * b₀ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hb₀u)
  have hb₀'' : b₀ * b₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb₀u)
  have hu₀'' : star u₀ * u₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hu₀
  have hh1 : h g₀ = 1 := by
    simp only [h, hg, ← Matrix.mul_assoc, hb₀', Matrix.one_mul, hu₀']
  have hhc : ContDiff ℝ ∞ h :=
    ((contDiff_const.mul contDiff_id).mul contDiff_const)
  refine ⟨fun y => b₀ * (1 + upperPart (ψ (h y))), fun y => exp (skewPart (ψ (h y))) * u₀,
    ?_, ?_, ?_⟩
  · have hc : ContDiffAt ℝ ∞ (fun y => ψ (h y)) g₀ := by
      have := hψc
      rw [← hh1] at this
      exact this.comp g₀ hhc.contDiffAt
    have hc' : ContDiffAt ℝ ∞ (fun y => upperPart (ψ (h y))) g₀ :=
      (upperPartCLM (F := F) (N := N)).contDiff.contDiffAt.comp g₀ hc
    exact contDiffAt_const.mul (contDiffAt_const.add hc')
  · have hc : ContDiffAt ℝ ∞ (fun y => ψ (h y)) g₀ := by
      have := hψc
      rw [← hh1] at this
      exact this.comp g₀ hhc.contDiffAt
    refine ContDiffAt.mul ?_ contDiffAt_const
    have hc' : ContDiffAt ℝ ∞ (fun y => skewPart (ψ (h y))) g₀ :=
      (skewPartCLM (F := F) (N := N)).contDiff.contDiffAt.comp g₀ hc
    exact (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp g₀ hc'
  · have hopen : e.target ∈ 𝓝 (h g₀) := by
      rw [hh1]
      exact e.open_target.mem_nhds htarget
    filter_upwards [hhc.continuous.continuousAt.preimage_mem_nhds hopen] with y hy
    refine ⟨hb₀.mul ((Matrix.blockTriangular_one).add (upperPart_isUpperTriangular _)), ?_, ?_⟩
    · exact Submonoid.mul_mem _ (exp_skewPart_mem _) hu₀
    · have hrt : chartMap (ψ (h y)) = h y := by
        rw [hψe]
        exact e.right_inv hy
      have hy' : y = b₀ * h y * u₀ := by
        simp only [h, ← Matrix.mul_assoc, hb₀'', Matrix.one_mul]
        rw [Matrix.mul_assoc, hu₀'', Matrix.mul_one]
      conv_lhs => rw [hy', ← hrt]
      simp only [chartMap, Matrix.mul_assoc]

/-- **Smooth local Iwasawa factorization at the identity, with derivatives.** Near `1`, an
invertible matrix `y` is `p(y) κ(y)` with `p(y)` upper triangular and `κ(y)` unitary, where
`p(1) = κ(1) = 1`, `p` and `κ` are smooth at `1`, and their derivatives at `1` are the two
components `upperPart` and `skewPart` of the decomposition `X = upperPart X + skewPart X`. -/
theorem exists_local_iwasawa_one :
    ∃ p κ : Matrix (Fin N) (Fin N) F → Matrix (Fin N) (Fin N) F,
      ContDiffAt ℝ ∞ p 1 ∧ ContDiffAt ℝ ∞ κ 1 ∧ p 1 = 1 ∧ κ 1 = 1 ∧
      HasFDerivAt p (upperPartCLM (F := F) (N := N)) 1 ∧
      HasFDerivAt κ (skewPartCLM (F := F) (N := N)) 1 ∧
      ∀ᶠ y in 𝓝 1, (p y).IsUpperTriangular ∧ κ y ∈ Matrix.unitaryGroup (Fin N) F ∧
        y = p y * κ y := by
  have hΦ : ContDiffAt ℝ ∞ (chartMap (F := F) (N := N)) 0 := contDiff_chartMap.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hΦ.toOpenPartialHomeomorph chartMap hasFDerivAt_chartMap hn with he
  set ψ := hΦ.localInverse hasFDerivAt_chartMap hn with hψ
  have hψe : ψ = e.symm := rfl
  have hψc : ContDiffAt ℝ ∞ ψ 1 := by
    have := hΦ.to_localInverse hasFDerivAt_chartMap hn
    rwa [chartMap_zero] at this
  have htarget : (1 : Matrix (Fin N) (Fin N) F) ∈ e.target := by
    have := hΦ.image_mem_toOpenPartialHomeomorph_target hasFDerivAt_chartMap hn
    rwa [chartMap_zero] at this
  have hψ1 : ψ 1 = 0 := by
    have hsrc : (0 : Matrix (Fin N) (Fin N) F) ∈ e.source :=
      hΦ.mem_toOpenPartialHomeomorph_source hasFDerivAt_chartMap hn
    have h0 := e.left_inv hsrc
    rw [← chartMap_zero]
    exact h0
  have hψd : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) F)) 1 := by
    have h := (hΦ.hasStrictFDerivAt' hasFDerivAt_chartMap hn).to_localInverse
    rw [chartMap_zero] at h
    exact h.hasFDerivAt
  refine ⟨fun y => 1 + upperPart (ψ y), fun y => exp (skewPart (ψ y)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffAt_const.add ((upperPartCLM (F := F) (N := N)).contDiff.contDiffAt.comp 1 hψc)
  · exact (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 1
      ((skewPartCLM (F := F) (N := N)).contDiff.contDiffAt.comp 1 hψc)
  · simp [hψ1, upperPart_zero]
  · simp [hψ1, skewPart_zero]
  · have h := ((upperPartCLM (F := F) (N := N)).hasFDerivAt.comp 1 hψd).const_add
      (1 : Matrix (Fin N) (Fin N) F)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun X => rfl)
  · have he' : HasFDerivAt (exp : Matrix (Fin N) (Fin N) F → Matrix (Fin N) (Fin N) F)
        (1 : Matrix (Fin N) (Fin N) F →L[ℝ] Matrix (Fin N) (Fin N) F)
        (skewPartCLM (ψ 1)) := by
      rw [skewPartCLM_apply, hψ1, skewPart_zero]
      exact hasFDerivAt_exp_zero
    have h := he'.comp 1 ((skewPartCLM (F := F) (N := N)).hasFDerivAt.comp 1 hψd)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun X => rfl)
  · filter_upwards [e.open_target.mem_nhds htarget] with y hy
    refine ⟨(Matrix.blockTriangular_one).add (upperPart_isUpperTriangular _),
      exp_skewPart_mem _, ?_⟩
    have hrt : chartMap (ψ y) = y := by
      rw [hψe]
      exact e.right_inv hy
    conv_lhs => rw [← hrt]
    rfl

end Langlands.NormalizedIntertwining.Archimedean
