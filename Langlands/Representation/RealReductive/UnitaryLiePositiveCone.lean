import Langlands.Representation.RealReductive.UnitaryLieCollisionValues
import Mathlib.Analysis.Matrix.PosDef

/-!
# Positive semidefinite support of a chamber collision value
-/

open Filter Function Langlands.Shimura Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexOrder ContDiff Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "D" => collisionDerivative ι n (0 : Angles)

open private unitaryMatrices_inv from
  Langlands.Representation.RealReductive.UnitaryRegularOrbital

/-- In the \(i\)-th factor the skew-adjoint Lie algebra coordinate \(X\) is
represented by the Hermitian matrix \(-\mathrm{i}JX\). The formula also
defines a map on all ambient matrices. -/
def unitaryLieHermitianCoordinate (p : ι → ℕ) (X : A) (i : ι) :
    Matrix (Fin n) (Fin n) ℂ :=
  (-Complex.I) • (signatureMatrix n (p i) * X i)

/-- The ambient cone on which every Hermitian coordinate is positive semidefinite. -/
def unitaryLiePositiveCone (p : ι → ℕ) : Set A :=
  {X | ∀ i, (unitaryLieHermitianCoordinate p X i).PosSemidef}

/-- Angles whose signs agree strictly with the corresponding signature entries. -/
def unitaryLiePositiveAngles (p : ι → ℕ) : Set Angles :=
  {θ | ∀ q : ι × Fin n, 0 < if q.2.val < p q.1 then θ q else -θ q}

theorem unitaryLieHermitianCoordinate_conj (g : G) (X : A) (i : ι) :
    unitaryLieHermitianCoordinate p (unitaryLieMatrixConjugation g X) i =
      (unitaryMatrices ι n p g i)ᴴ * unitaryLieHermitianCoordinate p X i *
        unitaryMatrices ι n p g i := by
  let J := signatureMatrix n (p i)
  let u := unitaryMatrices ι n p g i
  have hInv : unitaryMatrices ι n p g⁻¹ i = J * uᴴ * J :=
    congrFun (unitaryMatrices_inv g) i
  have hJ : J * J = 1 := signatureMatrix_sq n (p i)
  change (-Complex.I) • (J * (unitaryMatrices ι n p g⁻¹ i * X i * u)) =
    uᴴ * ((-Complex.I) • (J * X i)) * u
  rw [hInv, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    J * (J * uᴴ * J * X i * u) = (J * J) * (uᴴ * (J * X i) * u) := by noncomm_ring
    _ = _ := by rw [hJ, one_mul]

omit [Fintype ι] in
theorem unitaryLieHermitianCoordinate_torusAngleMap (θ : Angles) (i : ι) :
    unitaryLieHermitianCoordinate p (torusAngleMap ι n θ) i =
      diagonal fun a => ((if a.val < p i then θ (i, a) else -θ (i, a) : ℝ) : ℂ) := by
  rw [unitaryLieHermitianCoordinate, torusAngleMap_apply, signatureMatrix,
    diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  ext a
  by_cases ha : a.val < p i <;>
    simp [ha, smul_eq_mul, ← mul_assoc, mul_comm Complex.I] <;> simp [mul_assoc]

theorem unitaryLieMatrixConjugation_mem_positiveCone (g : G) {X : A}
    (hX : X ∈ unitaryLiePositiveCone p) :
    unitaryLieMatrixConjugation g X ∈ unitaryLiePositiveCone p := by
  intro i
  rw [unitaryLieHermitianCoordinate_conj]
  exact (hX i).conjTranspose_mul_mul_same (unitaryMatrices ι n p g i)

omit [Fintype ι] in
theorem torusAngleMap_mem_positiveCone {θ : Angles} (hθ : θ ∈ unitaryLiePositiveAngles p) :
    torusAngleMap ι n θ ∈ unitaryLiePositiveCone p := by
  intro i
  rw [unitaryLieHermitianCoordinate_torusAngleMap, posSemidef_diagonal_iff]
  exact fun a => Complex.zero_le_real.mpr (hθ (i, a)).le

omit [Fintype ι] in
theorem isClosed_unitaryLiePositiveCone (p : ι → ℕ) :
    IsClosed (unitaryLiePositiveCone (n := n) p) := by
  let H (i : ι) (X : A) := unitaryLieHermitianCoordinate p X i
  have hcone : unitaryLiePositiveCone (n := n) p = ⋂ i, {X : A | (H i X).PosSemidef} := by
    ext X
    simp only [unitaryLiePositiveCone, mem_ofPred_eq, mem_iInter, H]
  rw [hcone]
  refine isClosed_iInter fun i => ?_
  have hH : Continuous (H i) := by
    have hJ : Continuous (fun X : A => signatureMatrix n (p i) * X i) :=
      continuous_const.mul (continuous_apply i)
    exact hJ.const_smul (-Complex.I)
  have hpsd : {X : A | (H i X).PosSemidef} =
      {X : A | star (H i X) = H i X} ∩
        ⋂ v : Fin n → ℂ, {X : A | 0 ≤ star v ⬝ᵥ (H i X *ᵥ v)} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [hpsd]
  refine (isClosed_eq (continuous_star.comp hH) hH).inter (isClosed_iInter fun v => ?_)
  let Q (X : A) := star v ⬝ᵥ (H i X *ᵥ v)
  have hQ : Continuous Q := continuous_const.dotProduct (hH.matrix_mulVec continuous_const)
  have hnonneg : {X : A | 0 ≤ Q X} =
      {X : A | 0 ≤ (Q X).re} ∩ {X : A | 0 = (Q X).im} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, Complex.nonneg_iff]
  change IsClosed {X : A | 0 ≤ Q X}
  rw [hnonneg]
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hQ)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hQ))

theorem isOpen_unitaryLiePositiveAngles (p : ι → ℕ) :
    IsOpen (unitaryLiePositiveAngles (n := n) p) := by
  have he : unitaryLiePositiveAngles p =
      ⋂ q : ι × Fin n, {θ : Angles | 0 < if q.2.val < p q.1 then θ q else -θ q} := by
    ext θ
    simp only [unitaryLiePositiveAngles, mem_ofPred_eq, mem_iInter]
  rw [he]
  apply isOpen_iInter_of_finite
  intro q
  by_cases hq : q.2.val < p q.1
  · simpa only [hq, ite_true] using isOpen_lt continuous_const (continuous_apply q)
  · simpa only [hq, ite_false, neg_pos] using isOpen_lt (continuous_apply q) continuous_const

omit [Fintype ι] in
theorem exists_unitaryLiePositiveAngles_mem_chamber (p : ι → ℕ) :
    ∃ (w : UnitaryWeylGroup ι n) (θ : Angles),
      θ ∈ unitaryLieAngleChamber w ∧ θ ∈ unitaryLiePositiveAngles p := by
  let θ (q : ι × Fin n) : ℝ :=
    if q.2.val < p q.1 then (q.2.val : ℝ) + 1 else (q.2.val : ℝ) - n
  have hpos : θ ∈ unitaryLiePositiveAngles p := by
    intro q
    have hlt : (q.2.val : ℝ) < n := by exact_mod_cast q.2.isLt
    change 0 < if q.2.val < p q.1 then θ q else -θ q
    by_cases hq : q.2.val < p q.1
    · simp only [θ, hq, ite_true]
      positivity
    · simp only [θ, hq, ite_false, neg_sub]
      exact sub_pos.mpr hlt
  have hreg : θ ∈ unitaryLieRegularAngles := by
    intro i a b hab
    have haN : (a.val : ℝ) < n := by exact_mod_cast a.isLt
    have hbN : (b.val : ℝ) < n := by exact_mod_cast b.isLt
    have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
    apply Fin.ext
    have he : (a.val : ℝ) = b.val := by
      by_cases ha : a.val < p i <;> by_cases hb : b.val < p i <;>
        simp only [θ, ha, hb, ite_true, ite_false] at hab <;> linarith
    exact_mod_cast he
  rw [unitaryLieRegularAngles_eq_iUnion_chambers, mem_iUnion] at hreg
  obtain ⟨w, hw⟩ := hreg
  exact ⟨w, θ, hw, hpos⟩

/-- A chamber meeting the positive angle cone has zero collision value on
every test vanishing on the ambient positive semidefinite cone. -/
theorem unitaryLieChamberCollisionValue_eq_zero_of_vanishesOn_positiveCone
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (w : UnitaryWeylGroup ι n)
    {θ₀ : Angles} (hw : θ₀ ∈ unitaryLieAngleChamber w)
    (hθ₀ : θ₀ ∈ unitaryLiePositiveAngles p)
    (hvanish : ∀ X ∈ unitaryLiePositiveCone p, F X = 0) :
    unitaryLieChamberCollisionValue μ F w = 0 := by
  have hzero (θ : Angles) (hθ : θ ∈ unitaryLiePositiveAngles p) :
      unitaryWeightedLieOrbital μ F θ = 0 := by
    have hconj (g : G) : F (unitaryLieMatrixConjugation g (torusAngleMap ι n θ)) = 0 :=
      hvanish _ (unitaryLieMatrixConjugation_mem_positiveCone g (torusAngleMap_mem_positiveCone hθ))
    simp [unitaryWeightedLieOrbital, ← unitaryLieMatrixOrbitGroupIntegral_torusAngleMap,
      unitaryLieMatrixOrbitGroupIntegral, hconj]
  have hjet (θ : Angles) (hθ : θ ∈ unitaryLiePositiveAngles p) :
      D (unitaryWeightedLieOrbital μ F) θ = 0 := by
    have hmem : ∀ᶠ θ' in 𝓝 θ, θ' ∈ unitaryLiePositiveAngles p :=
      (isOpen_unitaryLiePositiveAngles p).mem_nhds hθ
    have hnear : unitaryWeightedLieOrbital μ F =ᶠ[𝓝 θ] 0 := hmem.mono hzero
    have he := (hnear.iteratedFDeriv ℝ (collisionRoots ι n (0 : Angles)).card).eq_of_nhds
    simp [collisionDerivative, he]
  let ray (t : ℝ) : Angles := t • θ₀
  have hcont : Continuous ray := continuous_id.smul continuous_const
  have hlim : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 (0 : Angles)) := by
    simpa [ray] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hchamber (t : ℝ) (ht : 0 < t) : ray t ∈ unitaryLieAngleChamber w := by
    intro i a b hab
    exact mul_lt_mul_of_pos_left (hw i hab) ht
  have hpositive (t : ℝ) (ht : 0 < t) : ray t ∈ unitaryLiePositiveAngles p := by
    intro q
    change 0 < if q.2.val < p q.1 then t * θ₀ q else -(t * θ₀ q)
    have hq := hθ₀ q
    change 0 < if q.2.val < p q.1 then θ₀ q else -θ₀ q at hq
    by_cases h : q.2.val < p q.1
    · simp only [h, ite_true] at hq ⊢
      exact mul_pos ht hq
    · simp only [h, ite_false] at hq ⊢
      rw [← mul_neg]
      exact mul_pos ht hq
  have hray : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝[unitaryLieAngleChamber w] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_mem_nhdsWithin.mono hchamber⟩
  have hzeroRay : (D (unitaryWeightedLieOrbital μ F) ∘ ray) =ᶠ[𝓝[>] (0 : ℝ)] 0 :=
    eventually_mem_nhdsWithin.mono fun t ht => hjet (ray t) (hpositive t ht)
  exact tendsto_nhds_unique ((tendsto_unitaryLieChamberCollisionValue μ hF hS w).comp hray)
    (tendsto_const_nhds.congr' hzeroRay.symm)

end

end Langlands.RealReductive
