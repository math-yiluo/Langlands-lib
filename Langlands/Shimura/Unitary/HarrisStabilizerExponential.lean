import Langlands.Representation.Archimedean.HarishChandraPairOneParameter
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Unitary.SimilitudePairChart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Matrix.Spectrum

/-! # The exponential of the Harris stabilizer -/

noncomputable section

open NormedSpace
open scoped Classical Matrix TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

section Matrix

open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "σ" => harrisArchimedeanInvolution n I d

/-- The exponential curve in the Harris stabilizer for a real tangent commuting
with the signature at the distinguished place. -/
def harrisStabilizerExp {X : HarrisLieAlgebra n I}
    (hreal : X ∈ harrisRealForm n I d) (hcompact : X ∈ harrisKAlgebra n I d) (t : ℝ) : K∞ :=
  ⟨harrisExpCurve X hreal t, mem_harrisKInfinity_of_commute d
    (((show Commute (X.matrices d) (signatureMatrix n (n - 1)) from hcompact).smul_left t).exp_left)⟩

theorem harrisStabilizerExp_isTangent {X : HarrisLieAlgebra n I}
    (hreal : X ∈ harrisRealForm n I d) (hcompact : X ∈ harrisKAlgebra n I d) :
    (harrisPair n I d).IsTangent (harrisStabilizerExp hreal hcompact) X :=
  isHarrisTangent_harrisExpCurve X hreal

@[simp] theorem harrisStabilizerExp_zero {X : HarrisLieAlgebra n I}
    (hreal : X ∈ harrisRealForm n I d) (hcompact : X ∈ harrisKAlgebra n I d) :
    harrisStabilizerExp hreal hcompact 0 = 1 :=
  Subtype.ext (harrisExpCurve_zero X hreal)

theorem harrisStabilizerExp_add {X : HarrisLieAlgebra n I}
    (hreal : X ∈ harrisRealForm n I d) (hcompact : X ∈ harrisKAlgebra n I d) (s t : ℝ) :
    harrisStabilizerExp hreal hcompact (s + t) =
      harrisStabilizerExp hreal hcompact s * harrisStabilizerExp hreal hcompact t := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext i
    change exp ((s + t) • X.matrices i) = exp (s • X.matrices i) * exp (t • X.matrices i)
    rw [add_smul, Matrix.exp_add_of_commute _ _
      (((Commute.refl (X.matrices i)).smul_left s).smul_right t)]
  · apply Units.ext
    change Real.exp ((s + t) * X.factor.re) =
      Real.exp (s * X.factor.re) * Real.exp (t * X.factor.re)
    rw [add_mul, Real.exp_add]

private theorem signatureAdjoint_of_commute {r : ℕ} {U : M}
    (h : Commute U (signatureMatrix n r)) :
    signatureAdjoint n r U = star U := by
  have hs := congrArg star h.eq
  rw [star_mul, star_mul, signatureMatrix_star] at hs
  change signatureMatrix n r * star U * signatureMatrix n r = star U
  rw [hs, mul_assoc, signatureMatrix_sq, mul_one]

private theorem exists_skew_log_commuting {r : ℕ} {U : M}
    (hU : U ∈ unitary M) (hJ : Commute U (signatureMatrix n r)) :
    ∃ Y : M, star Y = -Y ∧ exp Y = U ∧ Commute Y (signatureMatrix n r) := by
  let F : ℂ → ℂ := fun z => Complex.I * (Complex.arg z : ℂ)
  let Y : M := cfc F U
  have hf : ContinuousOn F (spectrum ℂ U) := (Matrix.finite_spectrum U).continuousOn _
  refine ⟨Y, ?_, ?_, hJ.cfc ?_ F⟩
  · dsimp [Y]
    rw [← cfc_star, ← cfc_neg]
    exact cfc_congr fun z _ => by simp [F, Complex.conj_ofReal]
  · dsimp [Y]
    have he : ContinuousOn (exp : ℂ → ℂ) (F '' spectrum ℂ U) := exp_continuous.continuousOn
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp' _ _ U he hf]
    conv_rhs => rw [← cfc_id' ℂ U]
    refine cfc_congr fun z hz => ?_
    have hn := spectrum.norm_eq_one_of_unitary hU hz
    have hlog : F z = Complex.log z :=
      Complex.ext (by simp [F, Complex.log_re, hn]) (by simp [F, Complex.log_im])
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hn
    simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log hz0
  · have hs := congrArg star hJ.eq
    rw [star_mul, star_mul, signatureMatrix_star] at hs
    exact hs.symm

private theorem exists_compact_matrix_logs (u : Kc) :
    ∃ Y : I → M, ∀ i, star (Y i) = -Y i ∧ exp (Y i) = (u.val.val : I → M) i ∧
      Commute (Y i) (signatureMatrix n (if i = d then n - 1 else n)) := by
  have h (i : I) := congrFun ((σ).mem_unitary_iff u.val.val |>.mp u.val.property) i
  have hlogs (i : I) : ∃ Y : M, star Y = -Y ∧ exp Y = (u.val.val : I → M) i ∧
      Commute Y (signatureMatrix n (if i = d then n - 1 else n)) := by
    let r := if i = d then n - 1 else n
    let U := (u.val.val : I → M) i
    have hcomm : Commute U (signatureMatrix n r) := by
      by_cases hi : i = d
      · subst i
        have hK := harrisKInfinity_commute n I d
          (harrisUnitaryCompactInclusion n I d u).property
        change Commute U (signatureMatrix n (n - 1)) at hK
        simpa only [r, ite_eq_left rfl] using hK
      · simp only [r, ite_eq_right hi, signatureMatrix_self]
        exact Commute.one_right U
    have hi : U * signatureAdjoint n r U = 1 := h i
    rw [signatureAdjoint_of_commute hcomm] at hi
    exact exists_skew_log_commuting (Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp hi, hi⟩) hcomm
  choose Y hY using hlogs
  exact ⟨Y, hY⟩

/-- Every element of the Harris matrix stabilizer is the exponential of a real
tangent in its stabilizer Lie algebra. -/
theorem exists_harrisStabilizerExp_eq (hn : 0 < n) (k : K∞) :
    ∃ (X : HarrisLieAlgebra n I) (hreal : X ∈ harrisRealForm n I d)
      (hcompact : X ∈ harrisKAlgebra n I d), harrisStabilizerExp hreal hcompact 1 = k := by
  let r := harrisAbsMultiplierRoot n I d k.val
  let c := Real.log (r : ℝ)
  let u := harrisKInfinityUnitaryProjection n I d hn k
  obtain ⟨Y, hY⟩ := exists_compact_matrix_logs u
  let X := HarrisLieAlgebra.mk ((2 * c : ℝ) : ℂ) (fun i => Y i + algebraMap ℝ M c)
  have hreal : X ∈ harrisRealForm n I d := by
    refine ⟨Complex.ofReal_im _, ?_⟩
    funext i
    let rᵢ := if i = d then n - 1 else n
    change (Y i + algebraMap ℝ M c) + signatureAdjoint n rᵢ (Y i + algebraMap ℝ M c) =
      algebraMap ℝ M ((2 * c : ℝ) : ℂ).re
    rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_algebraMap,
      signatureAdjoint_of_commute (hY i).2.2, (hY i).1, Complex.ofReal_re, two_mul, map_add]
    abel
  have hcompact : X ∈ harrisKAlgebra n I d := by
    change Commute (Y d + algebraMap ℝ M c) (signatureMatrix n (n - 1))
    have hd : Commute (Y d) (signatureMatrix n (n - 1)) := by simpa using (hY d).2.2
    exact hd.add_left (Algebra.commutes c _)
  refine ⟨X, hreal, hcompact, Subtype.ext ?_⟩
  have hr : 0 < (r : ℝ) :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Units.ne_zero ((σ).multiplier k.val)))
  have hc : Real.exp c = (r : ℝ) := Real.exp_log hr
  calc
    (harrisStabilizerExp hreal hcompact 1).val =
        harrisSplitCentralScalar n I d r * (harrisUnitaryCompactInclusion n I d u).val := by
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        funext i
        change exp ((1 : ℝ) • (Y i + algebraMap ℝ M c)) =
          algebraMap ℝ M (r : ℝ) * (u.val.val : I → M) i
        rw [one_smul, Matrix.exp_add_of_commute _ _ (Algebra.commutes c (Y i)).symm,
          (NormedSpace.map_exp (algebraMap ℝ M) (continuous_algebraMap _ _) c).symm,
          ← Real.exp_eq_exp_ℝ, hc, (hY i).2.1]
        exact (Algebra.commutes (r : ℝ) ((u.val.val : I → M) i)).symm
      · apply Units.ext
        change Real.exp (1 * ((2 * c : ℝ) : ℂ).re) = (r : ℝ) ^ 2 * 1
        rw [one_mul, Complex.ofReal_re, two_mul, Real.exp_add, hc, pow_two, mul_one]
    _ = k.val := harrisKInfinity_scalar_mul_projection hn k

/-- The Harris matrix stabilizer has a tangent one-parameter subgroup through
each element. -/
theorem harrisPair_hasTangentOneParameterSubgroups (hn : 0 < n) :
    (harrisPair n I d).HasTangentOneParameterSubgroups := by
  intro k
  obtain ⟨X, hreal, hcompact, h1⟩ := exists_harrisStabilizerExp_eq hn k
  exact ⟨harrisStabilizerExp hreal hcompact, X, harrisStabilizerExp_isTangent hreal hcompact,
    harrisStabilizerExp_zero hreal hcompact, harrisStabilizerExp_add hreal hcompact, h1⟩

end Matrix

namespace CentralSimpleUnitaryData

open scoped Matrix.Norms.Operator
open NumberField

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The inverse charts carry a tangent curve of the matrix pair to a tangent
curve of the Harris archimedean pair. -/
theorem archimedeanPair_tangent_of_matrix_tangent
    {γ : ℝ → harrisKInfinity n I d} {x : HarrisLieAlgebra n I}
    (h : (harrisPair n I d).IsTangent γ x) :
    (D.archimedeanPair C).IsTangent
      (fun t => (D.archimedeanCentralizerChartEquiv C).symm (γ t))
      ((D.complexLieChartEquiv C).symm x) := by
  have : Fintype I := Fintype.ofFinite I
  have hcomp : (harrisPair n I d).IsCompatible := harrisPair_isCompatible
  have h0 := hcomp.tangent_zero γ x h
  have hx := hcomp.tangent_mem_realForm γ x h
  have ht : IsHarrisTangent n I d (fun t => (γ t).val) x := h
  change x ∈ harrisRealForm n I d at hx
  rw [← D.complexLieChartEquiv_image_realForm C] at hx
  obtain ⟨_, ⟨X, rfl⟩, rfl⟩ := hx
  refine ⟨?_, X, LieEquiv.symm_apply_apply _ _, fun ℓ => ?_⟩
  · show (D.archimedeanCentralizerChartEquiv C).symm (γ 0) = 1
    rw [h0, map_one]
  let entry : (Fin n → Fin n → ℂ) ≃L[ℝ] M :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hm : HasDerivAt (fun t => ((γ t).val.val.1 : I → M))
      (D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X)).matrices 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    exact entry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (ht.2.2 i a))
  let e := D.realMatrixEquiv C
  let ℓ' : (I → M) →L[ℝ] ℝ := (ℓ ∘ₗ e.symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  have hd := ℓ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hm
  convert hd using 1
  · funext t
    rfl
  · rw [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.matrices_mk]
    change ℓ X = ℓ (e.symm (e X))
    rw [AlgEquiv.symm_apply_apply]

/-- Every element of the Harris archimedean centralizer belongs to a
one-parameter subgroup tangent for the actual pair. -/
theorem archimedeanPair_hasTangentOneParameterSubgroups :
    (D.archimedeanPair C).HasTangentOneParameterSubgroups := by
  intro k
  let e := D.archimedeanCentralizerChartEquiv C
  obtain ⟨γ, X, hγ, h0, hadd, h1⟩ :=
    harrisPair_hasTangentOneParameterSubgroups (Nat.zero_lt_of_lt C.rank_gt_one) (e k)
  refine ⟨fun t => e.symm (γ t), (D.complexLieChartEquiv C).symm X,
    D.archimedeanPair_tangent_of_matrix_tangent C hγ,
    ?_, fun s t => ?_, ?_⟩
  · simp only [h0, map_one]
  · simp only [hadd, map_mul]
  · simp only [h1, MulEquiv.symm_apply_apply]

end CentralSimpleUnitaryData

end Langlands.Shimura
