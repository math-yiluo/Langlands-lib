import Langlands.Shimura.PEL.HarrisNonEllipticDeformation

/-! # Compactness of conjugators for separated Harris diagonal spectra -/

noncomputable section

open Algebra Matrix NumberField Topology
open scoped Classical Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

section Matrices

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def spectralDenominator (d : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∏ k ∈ Finset.univ.erase i, (d i - d k)

private theorem spectralDenominator_ne_zero (d : Fin n → ℂ) (hd : Function.Injective d)
    (i : Fin n) : spectralDenominator d i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hk =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (hd h).symm

private def diagonalSpectralProjection (d : Fin n → ℂ) (i : Fin n) (Y : Mat) : Mat :=
  (spectralDenominator d i)⁻¹ • indexProduct Y (Finset.univ.erase i) d

private theorem continuous_indexProduct (s : Finset (Fin n)) :
    Continuous (fun p : (Fin n → ℂ) × Mat => indexProduct p.2 s p.1) := by
  have hl (l : List (Fin n)) :
      Continuous (fun p : (Fin n → ℂ) × Mat => linearProduct p.2 (l.map p.1)) := by
    induction l with
    | nil =>
      simpa [linearProduct] using
        (continuous_const : Continuous fun _ : (Fin n → ℂ) × Mat => (1 : Mat))
    | cons i l ih =>
      simp only [linearProduct, List.map_cons, List.prod_cons] at ih ⊢
      exact (continuous_snd.sub (((continuous_apply i).comp continuous_fst).smul
        continuous_const)).mul ih
  exact hl s.toList

private theorem continuousOn_diagonalSpectralProjection (i : Fin n) :
    ContinuousOn (fun p : (Fin n → ℂ) × Mat => diagonalSpectralProjection p.1 i p.2)
      {p | Function.Injective p.1} := by
  have h : Continuous (fun p : (Fin n → ℂ) × Mat => spectralDenominator p.1 i) :=
    continuous_finsetProd _ fun k _ => ((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply k).comp continuous_fst)
  exact (h.continuousOn.inv₀ (fun p hp => spectralDenominator_ne_zero p.1 hp i)).smul
    (continuous_indexProduct (Finset.univ.erase i)).continuousOn

private theorem diagonalSpectralProjection_conj (X : Matˣ) (d : Fin n → ℂ)
    (hd : Function.Injective d) (i : Fin n) :
    diagonalSpectralProjection d i ((X⁻¹ : Matˣ).val * diagonal d * X.val) =
      (X⁻¹ : Matˣ).val * diagonal (Pi.single i (1 : ℂ)) * X.val := by
  let s := Finset.univ.erase i
  have hdiag : indexProduct (diagonal d) s d =
      spectralDenominator d i • diagonal (Pi.single i (1 : ℂ)) := by
    rw [indexProduct_diagonal, ← diagonal_smul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [s, spectralDenominator]
    · have hzero : (∏ k ∈ s, (d j - d k)) = 0 :=
        Finset.prod_eq_zero (by simp [s, h]) (sub_self (d j))
      simp [hzero, Pi.single_eq_of_ne h]
  have hconj := indexProduct_conj X⁻¹ (diagonal d) s d
  rw [inv_inv] at hconj
  rw [diagonalSpectralProjection, hconj, hdiag,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ (spectralDenominator_ne_zero d hd i), one_smul]

private theorem norm_conj_diagonalSingle_apply (r : ℕ) (X : Matˣ) {c : ℝ} (hc : |c| = 1)
    (hX : X.val * signatureAdjoint n r X.val = algebraMap ℝ Mat c) (i j : Fin n) :
    ‖((X⁻¹ : Matˣ).val * diagonal (Pi.single i (1 : ℂ)) * X.val) j j‖ = ‖X.val i j‖ ^ 2 := by
  have hrow :
      ((X⁻¹ : Matˣ).val * diagonal (Pi.single i (1 : ℂ)) * X.val) j j =
        (X⁻¹ : Matˣ).val j i * X.val i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [Matrix.mul_diagonal]
    · intro k _ hki
      simp [Matrix.mul_diagonal, Pi.single_eq_of_ne hki]
    · simp
  have hsig : signatureAdjoint n r X.val = c • (X⁻¹ : Matˣ).val := by
    calc
      signatureAdjoint n r X.val =
          (X⁻¹ : Matˣ).val * (X.val * signatureAdjoint n r X.val) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by
        rw [hX, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]
  have he := congrArg (fun A : Mat => A j i) hsig
  rw [signatureAdjoint_eq, signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul] at he
  have hsign (k : Fin n) : ‖(if k.val < r then (1 : ℂ) else -1)‖ = 1 := by
    split_ifs <;> simp
  have hn := congrArg norm he
  simp only [norm_mul, hsign, Complex.norm_real,
    Real.norm_eq_abs, hc, one_mul, mul_one] at hn
  rw [hrow, norm_mul, ← hn, norm_star, pow_two]

end Matrices

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "P" => pointMatrices D C

/-- For diagonal points with spectra in a compact set of injective tuples, all
norm-one conjugators carrying one of the points into a prescribed compact set
lie in a single compact set. -/
def HarrisSeparatedDiagonalConjugatorCompactnessStatement : Prop :=
  ∀ (T : Set (I → Fin n → ℂ)), IsCompact T →
    (∀ d ∈ T, ∀ τ, Function.Injective (d τ)) →
    ∀ (L : Set G), IsCompact L →
    ∃ K : Set G₁, IsCompact K ∧
      ∀ d ∈ T, ∀ γ : G, (∀ τ, P γ τ = diagonal (d τ)) →
        ∀ x : G₁, x.val⁻¹ * γ * x.val ∈ L → x ∈ K

theorem harrisSeparatedDiagonalConjugatorCompactness :
    HarrisSeparatedDiagonalConjugatorCompactnessStatement D C := by
  intro T hT hinj L hL
  let Q : Set ((I → Fin n → ℂ) × G) := T ×ˢ L
  let p (z : (I → Fin n → ℂ) × G) (τ : I) (i j : Fin n) : ℂ :=
    diagonalSpectralProjection (z.1 τ) i (P z.2 τ) j j
  have hp : ContinuousOn p Q := by
    apply continuousOn_pi.mpr
    intro τ
    apply continuousOn_pi.mpr
    intro i
    let b (z : (I → Fin n → ℂ) × G) := (z.1 τ, P z.2 τ)
    have hb : Continuous b := ((continuous_apply τ).comp continuous_fst).prodMk
      ((continuous_apply τ).comp ((continuous_pointMatrices D C).comp continuous_snd))
    have hmap : Set.MapsTo b Q {v | Function.Injective v.1} := by
      intro z hz
      exact hinj z.1 (Set.mem_prod.mp hz).1 τ
    have hproj := (continuousOn_diagonalSpectralProjection i).comp hb.continuousOn hmap
    exact continuousOn_pi.mpr fun j =>
      ((continuous_id : Continuous (id : Mat → Mat)).matrix_elem j j).comp_continuousOn hproj
  obtain ⟨R, hR⟩ := (hT.prod hL).exists_bound_of_continuousOn hp
  let B : ℝ≥0 := ⟨max R 1, zero_le_one.trans (le_max_right _ _)⟩
  let K : Set G₁ := {g | ‖P g.val‖ ≤ (n : ℝ) * B}
  have hK : IsClosed K := isClosed_le
    ((continuous_pointMatrices D C).comp continuous_subtype_val).norm continuous_const
  refine ⟨K, isCompact_of_isClosed_of_pointMatrices_norm_le D C hK _ (fun g hg => hg), ?_⟩
  intro d hd γ hγ x hx
  change ‖P x.val‖ ≤ (n : ℝ) * B
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) B.coe_nonneg)).mpr
  intro τ
  let X := pointMatrixUnitAt D C x.val τ
  have hY : P (x.val⁻¹ * γ * x.val) τ = (X⁻¹ : Matˣ).val * diagonal (d τ) * X.val := by
    rw [pointMatrices_mul_apply, pointMatrices_mul_apply, hγ]
    rfl
  have hentry (i j : Fin n) : ‖P x.val τ i j‖ ≤ (B : ℝ) := by
    have hproj : ‖p (d, x.val⁻¹ * γ * x.val) τ i j‖ ≤ R := by
      exact (norm_le_pi_norm _ j).trans
        ((norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ τ).trans (hR _ ⟨hd, hx⟩)))
    have hX : X.val * signatureAdjoint n (if τ = C.distinguished then n - 1 else n) X.val =
        algebraMap ℝ Mat (multiplier σ x.val : ℝ) :=
      congrFun (pointMatrices_similitude D C x.val) τ
    change ‖diagonalSpectralProjection (d τ) i (P (x.val⁻¹ * γ * x.val) τ) j j‖ ≤ R at hproj
    rw [hY, diagonalSpectralProjection_conj X (d τ) (hinj d hd τ),
      norm_conj_diagonalSingle_apply _ X (abs_multiplier_normOne D x) hX] at hproj
    change ‖X.val i j‖ ≤ max R 1
    by_cases h : ‖X.val i j‖ ≤ 1
    · exact h.trans (le_max_right _ _)
    · exact (le_self_pow₀ (le_of_not_ge h) (by decide : (2 : ℕ) ≠ 0)).trans
        (hproj.trans (le_max_left _ _))
  rw [linfty_opNorm_def]
  change (↑(Finset.univ.sup fun i => ∑ j, ‖P x.val τ i j‖₊) : ℝ) ≤
    ((n * B : ℝ≥0) : ℝ)
  apply NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => ?_)
  calc
    ∑ j, ‖P x.val τ i j‖₊ ≤ ∑ _j : Fin n, B :=
      Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (hentry i j)
    _ = n * B := by simp

end Langlands.Shimura.KottwitzReal
