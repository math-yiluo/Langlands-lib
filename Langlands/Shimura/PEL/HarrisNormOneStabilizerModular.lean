import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisRankOneNormOneCompactPicture
import Langlands.Shimura.PEL.HarrisRankOneNormOneRealization
import Langlands.Shimura.PEL.HarrisRankOneRealTwist
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointModularCharacter
import Langlands.LinearAlgebra.HermitianIsotropicTangent
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # The modular character of the signed norm-one Harris line stabilizer

At the distinguished real place the matrix `P` of an element of the Harris
similitude group scales the Hermitian form `J` of signature `(r, 1)` on
`ℂ^(r+1)` by the multiplier `ν`: `Pᴴ J P = ν J`. The signed norm-one
stabilizer `P₁` of the isotropic line through `u = e₀ + e_r` is a closed
subgroup of the signed norm-one group `G₁`. This file computes the modular
character of `P₁`.

Evaluating the distinguished matrix coordinate of the Lie algebra of `G₁` at
`u` gives a surjection `harrisTangentEvaluation` onto the real tangent space of
the projectivized null cone at the line, with kernel the Lie algebra
`harrisStabilizerMatrixLie` of `P₁`. It intertwines the adjoint action of
`p ∈ P₁` with the tangent action of `a⁻¹ P`, where `P` is the distinguished
matrix of `p` and `a` its eigenvalue on `u`. Multiplicativity of determinants,
the tangent determinant of `HermitianIsotropicTangent`, the unimodularity of
`G₁` and the adjoint formula for the modular character then give
`modularCharacter_harrisNormOneIsotropicLineStabilizer`:
`Δ(p) = exp (2 r λ(p)) = |a|^(2r)`, with `λ = harrisRealRankOneLogWeight`. -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField MeasureTheory MeasureTheory.Measure NormedSpace
open Langlands.LinearLieGroup Matrix
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {r : ℕ}
  (D : CentralSimpleUnitaryData E F A (r + 1))
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) (hr : 0 < r)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "P₁" => harrisNormOneIsotropicLineStabilizer D C hr
local notation "M" => ((E →+* ℝ) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "J" => signatureMatrix (r + 1) r
local notation "u" => harrisIsotropicColumn hr
local notation "Md" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "V" => (Fin (r + 1) → ℂ)
local notation "𝔤" => sliceCentralizerMatrixLie D C (1 : G)
local notation "fG" => normOneSubgroupMatrixUnit D C (sliceCentralizer D (1 : G))
local notation "fP" => normOneSubgroupMatrixUnit D C (harrisNormOneIsotropicLineStabilizer D C hr)
local notation "Tan" => HermitianIsotropicTangent.Tangent (signatureMatrix (r + 1) r)
  (harrisIsotropicColumn hr)
local notation "Hyp" => HermitianIsotropicTangent.hyperplane (signatureMatrix (r + 1) r)
  (harrisIsotropicColumn hr)
local notation "Line" => HermitianIsotropicTangent.line (signatureMatrix (r + 1) r)
  (harrisIsotropicColumn hr)

private local instance : LocallyCompactSpace G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact locallyCompactSpace_normOne σ


/-! ### Matrix identities at the distinguished place -/

section MatrixIdentities

theorem signature_conj_eq_neg_of_skew {Y : Md} (hY : Yᴴ * J + J * Y = 0) :
    J * Yᴴ * J = -Y := by
  have h : Yᴴ * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
  rw [mul_assoc, h, mul_neg, ← mul_assoc, signatureMatrix_sq, one_mul]

theorem skew_of_signature_conj_eq_neg {Y : Md} (h : J * Yᴴ * J = -Y) :
    Yᴴ * J + J * Y = 0 := by
  calc Yᴴ * J + J * Y = Yᴴ * J + J * (-(J * Yᴴ * J)) := by rw [h, neg_neg]
    _ = 0 := by
      rw [mul_neg, ← mul_assoc, ← mul_assoc, signatureMatrix_sq, one_mul, add_neg_cancel]

theorem det_signatureMatrix_ne_zero : (signatureMatrix (r + 1) r).det ≠ 0 := by
  have h := congrArg Matrix.det (signatureMatrix_sq (r + 1) r)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem harrisIsotropicColumn_zero : harrisIsotropicColumn hr 0 = 1 := by
  have h0 : (0 : Fin (r + 1)) = Fin.castSucc ⟨0, hr⟩ := Fin.ext rfl
  rw [h0]
  unfold harrisIsotropicColumn
  rw [Fin.snoc_castSucc, Pi.single_eq_same]

/-- A companion of the isotropic column, paired to one with it. -/
theorem pairing_harrisIsotropicCompanion :
    HermitianIsotropicTangent.pairing J (Pi.single 0 1) u = 1 := by
  unfold HermitianIsotropicTangent.pairing
  rw [dotProduct, Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp [signatureMatrix, Matrix.mulVec_diagonal, harrisIsotropicColumn_zero hr, hr]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The exponential of a matrix acts on an eigenvector by the exponential
of the eigenvalue. -/
theorem exp_smul_mulVec_of_mulVec_eq {B : Md} {v : V} {c : ℂ} (h : B *ᵥ v = c • v)
    (t : ℝ) : exp (t • B) *ᵥ v = Complex.exp ((t : ℂ) * c) • v := by
  let L : Md →ₗ[ℂ] V :=
    { toFun := fun Y => Y *ᵥ v
      map_add' := fun Y Z => Matrix.add_mulVec Y Z v
      map_smul' := fun a Y => Matrix.smul_mulVec a Y v }
  have hpow (k : ℕ) : ((t : ℂ) • B) ^ k *ᵥ v = ((t : ℂ) * c) ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, h, Matrix.mulVec_smul,
        Matrix.mulVec_smul, ih, smul_smul, smul_smul]
      congr 1
      ring
  have hB : t • B = (t : ℂ) • B := (Complex.coe_smul t B).symm
  rw [hB, congrFun (NormedSpace.exp_eq_tsum ℂ) ((t : ℂ) • B)]
  change L (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • B) ^ k) = _
  rw [← LinearMap.coe_toContinuousLinearMap' L,
    ContinuousLinearMap.map_tsum (LinearMap.toContinuousLinearMap L)
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) • B))]
  have hterm (k : ℕ) : (LinearMap.toContinuousLinearMap L)
      (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • B) ^ k) =
        (((k.factorial : ℂ)⁻¹) • ((t : ℂ) * c) ^ k) • v := by
    rw [LinearMap.coe_toContinuousLinearMap', map_smul]
    change ((k.factorial : ℂ)⁻¹) • (((t : ℂ) • B) ^ k *ᵥ v) = _
    rw [hpow, smul_assoc]
  simp_rw [hterm]
  rw [(NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) * c)).tsum_smul_const,
    ← congrFun (NormedSpace.exp_eq_tsum ℂ) ((t : ℂ) * c), Complex.exp_eq_exp_ℂ]

end MatrixIdentities

/-! ### The distinguished evaluation of the ambient Lie algebra -/

theorem pointMatrices_one_eq : pointMatrices D C (1 : G) = 1 := by
  have h := congrArg (fun U : (M × ℝ)ˣ => (U : M × ℝ).1) (map_one (realPointMatrixUnit D C))
  exact h

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
theorem exp_fst_distinguished (Y : M × ℝ) :
    (exp Y).1 C.distinguished = exp (Y.1 C.distinguished) := by
  let f : (M × ℝ) →+* Md :=
    (Pi.evalRingHom (fun _ : E →+* ℝ => Md) C.distinguished).comp (RingHom.fst M ℝ)
  have hf : Continuous f := (continuous_apply C.distinguished).comp continuous_fst
  exact map_exp f hf Y

theorem skew_of_mem_sliceCentralizerMatrixLie_one {X : M × ℝ} (hX : X ∈ 𝔤) :
    (X.1 C.distinguished)ᴴ * J + J * X.1 C.distinguished = 0 := by
  obtain ⟨-, hs, -⟩ := (mem_sliceCentralizerMatrixLie_iff D C 1 X).mp hX
  have h := congrFun hs C.distinguished
  rw [harrisArchimedeanInvolution_apply_apply] at h
  simp only [harrisSignature, ↓reduceIte, Nat.add_sub_cancel, Pi.neg_apply,
    Matrix.star_eq_conjTranspose] at h
  exact skew_of_signature_conj_eq_neg h

/-- Evaluation of the distinguished matrix coordinate at the isotropic column. -/
def harrisDistinguishedEvaluation : (M × ℝ) →ₗ[ℝ] V where
  toFun X := X.1 C.distinguished *ᵥ u
  map_add' X Y := by
    simp only [Prod.fst_add, Pi.add_apply, Matrix.add_mulVec]
  map_smul' t X := by
    simp only [Prod.smul_fst, Pi.smul_apply, Matrix.smul_mulVec, RingHom.id_apply]

theorem harrisDistinguishedEvaluation_mem_hyperplane {X : M × ℝ} (hX : X ∈ 𝔤) :
    harrisDistinguishedEvaluation D C hr X ∈ Hyp :=
  LinearMap.mem_ker.mpr (HermitianIsotropicTangent.normalFunctional_mulVec_eq_zero
    (signatureMatrix_star (r + 1) r : (signatureMatrix (r + 1) r)ᴴ = _) (skew_of_mem_sliceCentralizerMatrixLie_one D C hX) u)

/-- The infinitesimal motion of the isotropic line under the ambient Lie algebra. -/
def harrisTangentEvaluation : 𝔤 →ₗ[ℝ] Tan :=
  (Line).mkQ ∘ₗ LinearMap.codRestrict Hyp
    ((harrisDistinguishedEvaluation D C hr).comp (𝔤).subtype)
    fun X => harrisDistinguishedEvaluation_mem_hyperplane D C hr X.property

theorem harrisTangentEvaluation_apply (X : 𝔤) :
    harrisTangentEvaluation D C hr X = (Line).mkQ
      ⟨X.val.1 C.distinguished *ᵥ u,
        harrisDistinguishedEvaluation_mem_hyperplane D C hr X.property⟩ := rfl

theorem harrisTangentEvaluation_surjective :
    Function.Surjective (harrisTangentEvaluation D C hr) := by
  intro t
  obtain ⟨x, rfl⟩ := (Line).mkQ_surjective t
  obtain ⟨Y, hY, hYu⟩ :=
    HermitianIsotropicTangent.exists_skew_mulVec_eq_of_normalFunctional_eq_zero
      (signatureMatrix_star (r + 1) r : (signatureMatrix (r + 1) r)ᴴ = _) (pairing_harrisIsotropicCompanion hr)
      (LinearMap.mem_ker.mp x.property)
  have hmem : ((Pi.single C.distinguished Y : M), (0 : ℝ)) ∈ 𝔤 := by
    refine (mem_sliceCentralizerMatrixLie_iff D C 1 _).mpr ⟨rfl, ?_, ?_⟩
    · funext i
      rw [harrisArchimedeanInvolution_apply_apply]
      by_cases hi : i = C.distinguished
      · subst hi
        simp only [Pi.single_eq_same, harrisSignature, ↓reduceIte, Nat.add_sub_cancel,
          Pi.neg_apply, Matrix.star_eq_conjTranspose]
        exact signature_conj_eq_neg_of_skew hY
      · simp only [Pi.single_eq_of_ne hi, star_zero, mul_zero, zero_mul, Pi.neg_apply,
          neg_zero]
    · rw [pointMatrices_one_eq]
      exact Commute.one_right _
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [harrisTangentEvaluation_apply]
  congr 1
  apply Subtype.ext
  change (Pi.single C.distinguished Y : M) C.distinguished *ᵥ u = x.val
  rw [Pi.single_eq_same]
  exact hYu

/-! ### The Lie algebra of the line stabilizer -/

private local instance : LocallyCompactSpace P₁ :=
  (isClosed_harrisNormOneIsotropicLineStabilizer D C hr).locallyCompactSpace

theorem isClosed_harrisStabilizerMatrixRange : IsClosed ((fP).range : Set (M × ℝ)ˣ) :=
  (isClosedEmbedding_normOneSubgroupMatrixUnit D C _
    (isClosed_harrisNormOneIsotropicLineStabilizer D C hr)).isClosed_range

/-- The Lie algebra of the closed matrix image of the signed norm-one
isotropic-line stabilizer. -/
abbrev harrisStabilizerMatrixLie : Submodule ℝ (M × ℝ) :=
  lieSubmodule (fP).range (isClosed_harrisStabilizerMatrixRange D C hr)

local notation "𝔭" => harrisStabilizerMatrixLie D C hr

theorem harrisStabilizerMatrixRange_le : (fP).range ≤ (fG).range := by
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨p.val, (mem_sliceCentralizer_iff_commute D).mpr (Commute.one_right _)⟩, rfl⟩

theorem mem_harrisStabilizerMatrixRange_iff (U : (M × ℝ)ˣ) :
    U ∈ (fP).range ↔ U ∈ (fG).range ∧
      ∃ a : ℂˣ, (U : M × ℝ).1 C.distinguished *ᵥ u = (a : ℂ) • u := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨harrisStabilizerMatrixRange_le D C hr ⟨p, rfl⟩, p.property⟩
  · rintro ⟨⟨g, rfl⟩, ha⟩
    exact ⟨⟨g.val, ha⟩, rfl⟩

theorem harrisStabilizerMatrixLie_le : 𝔭 ≤ 𝔤 := fun _ hX =>
  (mem_lieSubmodule _).mpr fun t =>
    harrisStabilizerMatrixRange_le D C hr ((mem_lieSubmodule _).mp hX t)

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
theorem expUnit_fst_distinguished (X : M × ℝ) (t : ℝ) :
    ((expUnit (M × ℝ) (t • X) : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished =
      exp (t • X.1 C.distinguished) := by
  rw [coe_expUnit]
  exact exp_fst_distinguished D C (t • X)

theorem mulVec_mem_span_of_mem_harrisStabilizerMatrixLie {X : M × ℝ} (hX : X ∈ 𝔭) :
    X.1 C.distinguished *ᵥ u ∈ (ℂ ∙ u) := by
  let S : Submodule ℝ V := (ℂ ∙ u).restrictScalars ℝ
  have hS : IsClosed (S : Set V) := S.closed_of_finiteDimensional
  let B : Md := X.1 C.distinguished
  have hc (t : ℝ) : exp (t • B) *ᵥ u ∈ S := by
    obtain ⟨-, a, ha⟩ :=
      (mem_harrisStabilizerMatrixRange_iff D C hr _).mp ((mem_lieSubmodule _).mp hX t)
    rw [expUnit_fst_distinguished] at ha
    change exp (t • B) *ᵥ u ∈ ℂ ∙ u
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  let L : Md →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun Y : Md => Y *ᵥ u
      map_add' := fun Y Z => Matrix.add_mulVec Y Z u
      map_smul' := fun a Y => Matrix.smul_mulVec a Y u }
  have hd : HasDerivAt (fun t : ℝ => exp (t • B) *ᵥ u) (B *ᵥ u) 0 := by
    have h := hasDerivAt_exp_smul_const B (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at h
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd
  exact hS.mem_of_tendsto hlim (Filter.Eventually.of_forall fun t =>
    S.smul_mem _ (S.sub_mem (hc _) (hc _)))

theorem mem_harrisStabilizerMatrixLie_of_mulVec_mem_span {X : M × ℝ} (hX : X ∈ 𝔤)
    (hu : X.1 C.distinguished *ᵥ u ∈ (ℂ ∙ u)) : X ∈ 𝔭 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  refine (mem_lieSubmodule _).mpr fun t => (mem_harrisStabilizerMatrixRange_iff D C hr _).mpr
    ⟨(mem_lieSubmodule _).mp hX t,
      Units.mk0 (Complex.exp ((t : ℂ) * c)) (Complex.exp_ne_zero _), ?_⟩
  rw [expUnit_fst_distinguished, Units.val_mk0]
  exact exp_smul_mulVec_of_mulVec_eq hc.symm t

/-- The kernel of the tangent evaluation is the stabilizer Lie algebra. -/
theorem harrisTangentEvaluation_eq_zero_iff (X : 𝔤) :
    harrisTangentEvaluation D C hr X = 0 ↔ X.val ∈ 𝔭 := by
  rw [harrisTangentEvaluation_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change X.val.1 C.distinguished *ᵥ u ∈ (ℂ ∙ u) ↔ _
  exact ⟨mem_harrisStabilizerMatrixLie_of_mulVec_mem_span D C hr X.property,
    mulVec_mem_span_of_mem_harrisStabilizerMatrixLie D C hr⟩

/-! ### Equivariance of the tangent evaluation -/

theorem signature_similitude_of_mul {P Pinv : Md} (hinv : Pinv * P = 1) {c : ℂ}
    (h : P * (J * Pᴴ * J) = c • 1) : Pᴴ * J * P = c • J := by
  have h1 : J * Pᴴ * J = c • Pinv := by
    calc J * Pᴴ * J = Pinv * (P * (J * Pᴴ * J)) := by rw [← mul_assoc Pinv, hinv, one_mul]
      _ = c • Pinv := by rw [h, mul_smul_comm, mul_one]
  calc Pᴴ * J * P = J * (J * Pᴴ * J) * P := by
        simp only [← mul_assoc, signatureMatrix_sq, one_mul]
    _ = c • J := by rw [h1, mul_smul_comm, smul_mul_assoc, mul_assoc, hinv, mul_one]

theorem signature_similitude_smul {P : Md} {ν : ℝ} (hP : Pᴴ * J * P = (ν : ℂ) • J) (a : ℂ) :
    (a⁻¹ • P)ᴴ * J * (a⁻¹ • P) = ((ν * (Complex.normSq a)⁻¹ : ℝ) : ℂ) • J := by
  calc (a⁻¹ • P)ᴴ * J * (a⁻¹ • P) = (a⁻¹ * star a⁻¹) • (Pᴴ * J * P) := by
        simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by
      rw [hP, smul_smul]
      congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.normSq_eq_conj_mul_self, mul_inv,
        star_inv₀, Complex.star_def]
      ring

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
theorem units_inv_mul_distinguished (U : (M × ℝ)ˣ) :
    ((U⁻¹ : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished * (U : M × ℝ).1 C.distinguished = 1 := by
  have h := congrArg (fun Y : M × ℝ => Y.1 C.distinguished) (Units.inv_mul U)
  exact h

/-- Every element of the ambient matrix group is a similitude of the signature
form at the distinguished place, with its multiplier of square one. -/
theorem signature_similitude_of_mem_ambient (g : (fG).range) :
    ((g.val : M × ℝ).1 C.distinguished)ᴴ * J * (g.val : M × ℝ).1 C.distinguished =
      (((g.val : M × ℝ).2 : ℝ) : ℂ) • J ∧ ((g.val : M × ℝ).2) ^ 2 = 1 := by
  obtain ⟨hν, hs, -⟩ := (mem_sliceCentralizerMatrixRange_iff D C 1 g.val).mp g.property
  refine ⟨signature_similitude_of_mul (units_inv_mul_distinguished D C g.val) ?_, hν⟩
  have h := congrFun hs C.distinguished
  rw [Pi.mul_apply, harrisArchimedeanInvolution_apply_apply] at h
  simp only [harrisSignature, ↓reduceIte, Nat.add_sub_cancel,
    Matrix.star_eq_conjTranspose] at h
  rw [h, Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]

theorem harrisAmbient_isExpLieAlgebra : IsExpLieAlgebra (fG).range 𝔤 :=
  normOneSubgroupMatrix_isExpLieAlgebra D C _ (isClosed_sliceCentralizer D 1)

theorem harrisStabilizer_isExpLieAlgebra : IsExpLieAlgebra (fP).range 𝔭 :=
  normOneSubgroupMatrix_isExpLieAlgebra D C _
    (isClosed_harrisNormOneIsotropicLineStabilizer D C hr)

/-- The tangent evaluation intertwines the adjoint action with the action
of the rescaled distinguished matrix on the tangent space. -/
theorem harrisTangentEvaluation_adjoint (g : (fG).range) {a : ℂˣ}
    (ha : (g.val : M × ℝ).1 C.distinguished *ᵥ u = (a : ℂ) • u) {q : ℝ}
    (hQ : ((↑a⁻¹ : ℂ) • (g.val : M × ℝ).1 C.distinguished)ᴴ * J *
      ((↑a⁻¹ : ℂ) • (g.val : M × ℝ).1 C.distinguished) = (q : ℂ) • J)
    (hQu : ((↑a⁻¹ : ℂ) • (g.val : M × ℝ).1 C.distinguished) *ᵥ u = u) (X : 𝔤) :
    harrisTangentEvaluation D C hr ((harrisAmbient_isExpLieAlgebra D C).adjoint g X) =
      HermitianIsotropicTangent.tangentAction hQ hQu (harrisTangentEvaluation D C hr X) := by
  rw [harrisTangentEvaluation_apply, harrisTangentEvaluation_apply,
    HermitianIsotropicTangent.tangentAction_mk]
  congr 1
  apply Subtype.ext
  have hinv := units_inv_mul_distinguished D C g.val
  set P : Md := (g.val : M × ℝ).1 C.distinguished with hPdef
  set Pinv : Md := ((g.val⁻¹ : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished with hPinvdef
  have hPinv : Pinv *ᵥ u = (↑a⁻¹ : ℂ) • u := by
    calc Pinv *ᵥ u = (↑a⁻¹ : ℂ) • (Pinv *ᵥ ((a : ℂ) • u)) := by
          rw [Matrix.mulVec_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_smul]
      _ = _ := by rw [← ha, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  change (P * X.val.1 C.distinguished * Pinv) *ᵥ u =
    ((↑a⁻¹ : ℂ) • P) *ᵥ (X.val.1 C.distinguished *ᵥ u)
  rw [← Matrix.mulVec_mulVec, hPinv, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec]

/-! ### The determinant of the adjoint action -/

/-- The matrix image of a stabilizer element, viewed in the ambient matrix group. -/
def harrisStabilizerAmbient (p : P₁) : (fG).range :=
  ⟨fP p, harrisStabilizerMatrixRange_le D C hr ⟨p, rfl⟩⟩

/-- The ambient adjoint determinant of a stabilizer element splits into the
stabilizer adjoint determinant and the determinant of the tangent action. -/
theorem det_adjoint_harrisAmbient_eq_mul (p : P₁) {a : ℂˣ}
    (ha : ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished *ᵥ u = (a : ℂ) • u) {q : ℝ}
    (hQ : ((↑a⁻¹ : ℂ) • ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished)ᴴ * J *
      ((↑a⁻¹ : ℂ) • ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished) = (q : ℂ) • J)
    (hQu : ((↑a⁻¹ : ℂ) • ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished) *ᵥ u = u) :
    ((harrisAmbient_isExpLieAlgebra D C).adjoint
        (harrisStabilizerAmbient D C hr p)).toLinearMap.det =
      ((harrisStabilizer_isExpLieAlgebra D C hr).adjoint
        ((fP).rangeRestrict p)).toLinearMap.det *
        (HermitianIsotropicTangent.tangentAction hQ hQu).det := by
  let τ := harrisTangentEvaluation D C hr
  have hτ := harrisTangentEvaluation_surjective D C hr
  let F := ((harrisAmbient_isExpLieAlgebra D C).adjoint
    (harrisStabilizerAmbient D C hr p)).toLinearMap
  let T := HermitianIsotropicTangent.tangentAction hQ hQu
  have hτF (X : 𝔤) : τ (F X) = T (τ X) :=
    harrisTangentEvaluation_adjoint D C hr (harrisStabilizerAmbient D C hr p) ha hQ hQu X
  let K := LinearMap.ker τ
  have hK : K ≤ K.comap F := fun X hX => by
    rw [Submodule.mem_comap, LinearMap.mem_ker, hτF, LinearMap.mem_ker.mp hX, map_zero]
  let : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
  let : Module.Free ℝ (𝔤 ⧸ K) := Module.Free.of_divisionRing ℝ (𝔤 ⧸ K)
  let e₁ : K ≃ₗ[ℝ] 𝔭 :=
    { toFun := fun X =>
        ⟨X.val.val, (harrisTangentEvaluation_eq_zero_iff D C hr X.val).mp X.property⟩
      invFun := fun Y => ⟨⟨Y.val, harrisStabilizerMatrixLie_le D C hr Y.property⟩,
        (harrisTangentEvaluation_eq_zero_iff D C hr _).mpr Y.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrestrict : e₁.toLinearMap ∘ₗ F.restrict hK ∘ₗ e₁.symm.toLinearMap =
      ((harrisStabilizer_isExpLieAlgebra D C hr).adjoint
        ((fP).rangeRestrict p)).toLinearMap := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    rfl
  let e₂ := τ.quotKerEquivOfSurjective hτ
  have hquot : e₂.toLinearMap ∘ₗ K.mapQ K F hK ∘ₗ e₂.symm.toLinearMap = T := by
    apply LinearMap.ext
    intro t
    obtain ⟨X, rfl⟩ := hτ t
    change e₂ (K.mapQ K F hK (e₂.symm (τ X))) = T (τ X)
    rw [τ.quotKerEquivOfSurjective_symm_apply hτ X]
    change e₂ (K.mkQ (F X)) = T (τ X)
    rw [← hτF]
    rfl
  rw [LinearMap.det_eq_det_mul_det K F hK, ← LinearMap.det_conj (F.restrict hK) e₁, hrestrict,
    ← LinearMap.det_conj (K.mapQ K F hK) e₂, hquot]

/-! ### Unimodularity of the ambient group -/

section Modular

variable [Module.Finite ℚ A]

include C in
/-- The signed norm-one group is unimodular. -/
theorem modularCharacter_normOne_eq_one (g : G₁) : modularCharacter g = 1 := by
  let μ : Measure G₁ := haar
  have := isMulRightInvariant_normOne D C μ
  change modularCharacterFun g = 1
  rw [modularCharacterFun_eq_haarScalarFactor μ]
  simp only [map_mul_right_eq_self, haarScalarFactor_self]

/-- The adjoint action of the ambient matrix group has determinant of absolute value one. -/
theorem abs_det_adjoint_harrisAmbient (g : (fG).range) :
    |((harrisAmbient_isExpLieAlgebra D C).adjoint g).toLinearMap.det| = 1 := by
  let hGx := harrisAmbient_isExpLieAlgebra D C
  let : LocallyCompactSpace (fG).range := hGx.locallyCompactSpace
  let φ : sliceCentralizer D (1 : G) ≃ₜ* G₁ :=
    { toFun := fun x => x.val
      invFun := fun x => ⟨x, (mem_sliceCentralizer_iff_commute D).mpr (Commute.one_right x.val)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let e : (fG).range ≃ₜ* G₁ :=
    (normOneSubgroupMatrixEquiv D C _ (isClosed_sliceCentralizer D 1)).symm.trans φ
  have h1 : modularCharacter g = 1 := by
    rw [← Langlands.Aubert.General.modularCharacter_continuousMulEquiv e g]
    exact modularCharacter_normOne_eq_one D C (e g)
  have h : (modularCharacter g : ℝ) = hGx.absDetAdjoint g := hGx.modularCharacter_eq_absDetAdjoint g
  rw [h1, NNReal.coe_one] at h
  exact h.symm

/-! ### The modular character of the line stabilizer -/

/-- The modular character of the signed norm-one isotropic-line stabilizer
is the `2r`-th power of the absolute value of the eigenvalue on the isotropic
line: `Δ(p) = exp (2 r λ(p))` for the relative logarithm `λ`. -/
theorem modularCharacter_harrisNormOneIsotropicLineStabilizer (p : P₁) :
    (modularCharacter p : ℝ) =
      Real.exp (2 * r * harrisRealRankOneLogWeight D C hr p.val.val) := by
  let p' : harrisIsotropicLineStabilizer (I := E →+* ℝ) (d := C.distinguished) hr :=
    ⟨chart p.val.val, p.property⟩
  let a : ℂˣ := harrisIsotropicLineCharacter hr p'
  have ha : ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished *ᵥ u = (a : ℂ) • u :=
    harrisIsotropicLineCharacter_smul hr p'
  -- the modular character is the adjoint determinant on the stabilizer Lie algebra
  have hmod : (modularCharacter p : ℝ) = |((harrisStabilizer_isExpLieAlgebra D C hr).adjoint
      ((fP).rangeRestrict p)).toLinearMap.det| := by
    let hPx := harrisStabilizer_isExpLieAlgebra D C hr
    let : LocallyCompactSpace (fP).range := hPx.locallyCompactSpace
    let e := normOneSubgroupMatrixEquiv D C P₁
      (isClosed_harrisNormOneIsotropicLineStabilizer D C hr)
    rw [← Langlands.Aubert.General.modularCharacter_continuousMulEquiv e p]
    exact hPx.modularCharacter_eq_absDetAdjoint (e p)
  -- the relative logarithm is the logarithm of the eigenvalue
  have hlog : harrisRealRankOneLogWeight D C hr p.val.val = Real.log ‖(a : ℂ)‖ := by
    have hm1 : |(((harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).multiplier
        (p' : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished) : ℝˣ) : ℝ)| = 1 := by
      change |(((harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).multiplier
        (chart p.val.val) : ℝˣ) : ℝ)| = 1
      have hmul : (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).multiplier
          (chart p.val.val) = multiplier σ p.val.val :=
        C.realSimilitudesEquiv_multiplier D.totallyRealBasis p.val.val
      rw [hmul]
      refine (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp ?_
      rw [sq_abs]
      have h2 : (multiplier σ p.val.val) ^ 2 = 1 := p.val.property
      have h3 := congrArg (fun x : ℝˣ => (x : ℝ)) h2
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h3
      exact h3
    refine (harrisRankOneCompactLogWeight_on_stabilizer hr p').trans ?_
    simp only [harrisIsotropicLineLogModulus, hm1, Real.log_one, zero_div, sub_zero]
    rfl
  -- the similitude data of the rescaled distinguished matrix
  obtain ⟨hsim, hν⟩ := signature_similitude_of_mem_ambient D C (harrisStabilizerAmbient D C hr p)
  have hsim' : (((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished)ᴴ * J *
      ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished =
        ((((fP p : (M × ℝ)ˣ) : M × ℝ).2 : ℝ) : ℂ) • J := hsim
  have hν' : (((fP p : (M × ℝ)ˣ) : M × ℝ).2) ^ 2 = 1 := hν
  generalize ((fP p : (M × ℝ)ˣ) : M × ℝ).2 = ν at hsim' hν'
  have hQ : ((↑a⁻¹ : ℂ) • ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished)ᴴ * J *
      ((↑a⁻¹ : ℂ) • ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished) =
        ((ν * (Complex.normSq (a : ℂ))⁻¹ : ℝ) : ℂ) • J := by
    rw [Units.val_inv_eq_inv_val]
    exact signature_similitude_smul hsim' (a : ℂ)
  have hQu : ((↑a⁻¹ : ℂ) • ((fP p : (M × ℝ)ˣ) : M × ℝ).1 C.distinguished) *ᵥ u = u := by
    rw [Matrix.smul_mulVec, ha, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]
  have hdet := det_adjoint_harrisAmbient_eq_mul D C hr p ha hQ hQu
  have habs := abs_det_adjoint_harrisAmbient D C (harrisStabilizerAmbient D C hr p)
  have htan := HermitianIsotropicTangent.abs_det_tangentAction_mul_abs
    (signatureMatrix_star (r + 1) r : (signatureMatrix (r + 1) r)ᴴ = _)
    det_signatureMatrix_ne_zero hQ (pairing_harrisIsotropicCompanion hr) hQu
  rw [hdet, abs_mul] at habs
  have hνabs : |ν| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg ν) two_ne_zero).mp (by rw [sq_abs]; exact hν')
  have hn : 0 < Complex.normSq (a : ℂ) := Complex.normSq_pos.mpr a.ne_zero
  have hq : |ν * (Complex.normSq (a : ℂ))⁻¹| = (Complex.normSq (a : ℂ))⁻¹ := by
    rw [abs_mul, hνabs, one_mul, abs_inv, abs_of_pos hn]
  rw [hq, Fintype.card_fin, pow_succ] at htan
  have hT : |(HermitianIsotropicTangent.tangentAction hQ hQu).det| =
      (Complex.normSq (a : ℂ))⁻¹ ^ r :=
    mul_right_cancel₀ (inv_ne_zero hn.ne') htan
  rw [hT, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hn.ne')] at habs
  have hrhs : Real.exp (2 * r * Real.log ‖(a : ℂ)‖) = Complex.normSq (a : ℂ) ^ r := by
    rw [show (2 * r * Real.log ‖(a : ℂ)‖ : ℝ) = ((2 * r : ℕ) : ℝ) * Real.log ‖(a : ℂ)‖ by
        push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr a.ne_zero), pow_mul,
      Complex.normSq_eq_norm_sq]
  rw [hmod, habs, hlog, hrhs]

end Modular

end Langlands.Shimura.KottwitzReal
