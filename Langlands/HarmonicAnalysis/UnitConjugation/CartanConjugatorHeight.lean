import Langlands.HarmonicAnalysis.UnitConjugation.AlgebraIntertwinerDescent
import Langlands.HarmonicAnalysis.UnitConjugation.FiniteCartanDiagonalChart
import Langlands.HarmonicAnalysis.UnitConjugation.RegularDiscriminantTransport
import Langlands.HarmonicAnalysis.UnitConjugation.SplitProductConjugatorHeight
import Langlands.LocalField.FiniteExtension

/-! # Quantitative representatives of regular Cartan conjugators -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Algebra.TensorProduct HarishChandraSchwartz Matrix Module Set
open scoped TensorProduct

universe u v w j

private def splitMatrixCoordinates {K : Type u} [Field K] {ι : Type j} (d : ι → ℕ) :
    SplitMatrixProduct K d ≃ₗ[K] (SplitMatrixEntry d → K) where
  toFun M p := M p.1 p.2.1 p.2.2
  invFun f i j k := f ⟨i, j, k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_leftRegularMatrix_entry_bound
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    {A : Type v} [Ring A] [Algebra K A] {I : Type w} [Fintype I] [DecidableEq I]
    (b : Basis I K A) {ι : Type j} [Fintype ι] {d : ι → ℕ} (e : A ≃ₐ[K] SplitMatrixProduct K d) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (a : SplitMatrixProduct K d) (R : ℝ), 0 ≤ R →
      (∀ i j k, ‖a i j k‖ ≤ R) → ∀ j k, ‖leftRegularMatrix b (e.symm a) j k‖ ≤ M * R := by
  let V := SplitMatrixEntry d → K
  let c : SplitMatrixProduct K d ≃ₗ[K] V := splitMatrixCoordinates d
  let φ : V →ₗ[K] Matrix I I K := (leftRegularMatrix b).toLinearMap.comp
    (e.symm.toLinearEquiv.toLinearMap.comp c.symm.toLinearMap)
  let ℓ (j k : I) : V →L[K] K :=
    ((LinearMap.proj k).comp ((LinearMap.proj j).comp φ)).toContinuousLinearMap
  let M := 1 + ∑ p : I × I, ‖ℓ p.1 p.2‖
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨M, hM, fun a R hR ha j k => ?_⟩
  have hℓ : ‖ℓ j k‖ ≤ M :=
    (Finset.single_le_sum (f := fun p : I × I => ‖ℓ p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (j, k))).trans (le_add_of_nonneg_left zero_le_one)
  have hn : ‖c a‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr fun p => ha p.1 p.2.1 p.2.2
  have heq : ℓ j k (c a) = leftRegularMatrix b (e.symm a) j k := by
    change leftRegularMatrix b (e.symm (c.symm (c a))) j k = _
    rw [c.symm_apply_apply]
  rw [← heq]
  exact ((ℓ j k).le_opNorm (c a)).trans (mul_le_mul hℓ hn (norm_nonneg _) (zero_le_one.trans hM))

/-- For conjugate points in a compact set, with the first point regular in a
fixed Cartan, a representative conjugating them has size bounded by a power
of the reciprocal adjoint discriminant. -/
def CartanConjugatorHeightProperty (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A]
    {I : Type w} [Fintype I] [DecidableEq I] [Nonempty I] (b : Basis I F A) : Prop :=
  letI := LocalGalois.localNormedField F
  ∀ x ∈ regularSet F A, ∀ K : Set A, IsCompact K →
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∀ y ∈ K, y ∈ regularSet F A → Commute x y →
      ∀ g : Aˣ, (g : A) * y * ((g⁻¹ : Aˣ) : A) ∈ K →
        ∃ h : Aˣ, (h : A) * y * ((h⁻¹ : Aˣ) : A) = (g : A) * y * ((g⁻¹ : Aˣ) : A) ∧
          glNorm (leftRegularUnitMatrix b h) ≤ C * (max 1 ‖adjointEta F y‖⁻¹) ^ n

/-- For conjugate points in a compact set, with the first point regular in a
fixed Cartan, a representative conjugating them has size bounded by a power
of the reciprocal adjoint discriminant. -/
def CartanConjugatorHeightStatement (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A]
    {I : Type w} [Fintype I] [DecidableEq I] [Nonempty I] (b : Basis I F A) : Prop :=
  letI := LocalGalois.localNormedField F
  ∀ x ∈ regularSet F A, ∀ K : Set A, IsCompact K →
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∀ y ∈ K, y ∈ regularSet F A → Commute x y →
      ∀ g : Aˣ, (g : A) * y * ((g⁻¹ : Aˣ) : A) ∈ K →
        ∃ h : Aˣ, (h : A) * y * ((h⁻¹ : Aˣ) : A) = (g : A) * y * ((g⁻¹ : Aˣ) : A) ∧
          glNorm (leftRegularUnitMatrix b h) ≤ C * (max 1 ‖adjointEta F y‖⁻¹) ^ n

set_option maxHeartbeats 1200000 in
theorem cartanConjugatorHeight (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A]
    {I : Type w} [Fintype I] [DecidableEq I] [Nonempty I] (b : Basis I F A) :
    CartanConjugatorHeightStatement F A b := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  intro x hx K hK
  obtain ⟨m, d, L, e, hChart⟩ := finiteCartanDiagonalChart x hx
  let E := L.toIntermediateField
  have : FiniteDimensional F E := L.finiteDimensional
  let : NontriviallyNormedField E := LocalField.FiniteExtension.normedField F E
  let : NormedAlgebra F E := LocalField.FiniteExtension.normedAlgebra F E
  let : IsUltrametricDist E := LocalField.FiniteExtension.ultrametric F E
  let : CompleteSpace E := FiniteDimensional.complete F E
  let T := E ⊗[F] A
  let P := SplitMatrixProduct E d
  let eB := Algebra.TensorProduct.basis E b
  let ιA : A →ₐ[F] T := includeRight
  let φ : A →ₐ[F] P := (e.toAlgHom.restrictScalars F).comp ιA
  let c : P ≃ₗ[E] (SplitMatrixEntry d → E) := splitMatrixCoordinates d
  let f : A →ₗ[F] (SplitMatrixEntry d → E) := (c.restrictScalars F).toLinearMap.comp φ.toLinearMap
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  have hCoords (a : A) (ha : a ∈ K) (p : SplitMatrixEntry d) :
      ‖φ a p.1 p.2.1 p.2.2‖ ≤ R :=
    (norm_le_pi_norm (f a) p).trans ((hR₀ a ha).trans (le_max_right _ _))
  obtain ⟨M, hM, hNorm⟩ := exists_leftRegularMatrix_entry_bound eB e
  obtain ⟨C₀, hC₀, hDesc⟩ := algebraIntertwinerDescent b (Module.finBasis F E)
  let n := Fintype.card I
  let N := Fintype.card (SplitMatrixEntry d)
  let s := Finset.univ.sup d
  let R₁ := M * (R ^ (N + 1)) ^ s
  have hR₁ : 1 ≤ R₁ := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (one_le_pow₀ hR))
  refine ⟨C₀ * R₁ ^ (2 * n), s * (2 * n),
    one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hR₁), ?_⟩
  intro y hy hyReg hComm g hY
  let Y := (g : A) * y * ((g⁻¹ : Aˣ) : A)
  obtain ⟨a, ha, hD⟩ := hChart y hyReg hComm
  let D : P := fun i => diagonal (a i)
  have hDy : φ y = D := hD
  have hEta : adjointEta E D = algebraMap F E (adjointEta F y) := by
    rw [← hDy]
    change adjointEta E (e ((1 : E) ⊗ₜ[F] y)) = _
    have he : RegularDiscriminantTransportStatement E T P := adjointEta_algEquiv
    exact (he e ((1 : E) ⊗ₜ[F] y)).trans (adjointEta_baseChange E y)
  have hDreg : D ∈ regularSet E P := by
    change adjointEta E D ≠ 0
    rw [hEta]
    simpa only [map_zero] using (algebraMap F E).injective.ne hyReg
  let u := Units.map φ.toMonoidHom g
  have hYeq : (u : P) * D * ((u⁻¹ : Pˣ) : P) = φ Y := by
    rw [← hDy]
    change φ (g : A) * φ y * φ ((g⁻¹ : Aˣ) : A) = _
    rw [← map_mul, ← map_mul]
  have hEigen (i : Fin m) (j : Fin (d i)) : ‖a i j‖ ≤ R := by
    simpa only [hDy, D, diagonal_apply_eq] using hCoords y hy ⟨i, j, j⟩
  obtain ⟨v, hv, hvNorm⟩ := splitProductConjugatorHeight (F := E) (ι := Fin m) d a ha hDreg
    u R hR hEigen (fun i j k => hYeq.symm ▸ hCoords Y hY ⟨i, j, k⟩)
  let B := (max 1 (R ^ (N + 1) / ‖adjointEta E D‖)) ^ s
  have hB : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  let vE : Tˣ := Units.map (e.symm : P →ₐ[E] T).toMonoidHom v
  have hInter : (vE : T) * ιA y = ιA Y * (vE : T) := by
    apply e.injective
    rw [map_mul, map_mul]
    have hve : e (vE : T) = (v : P) := e.apply_symm_apply _
    rw [hve]
    change (v : P) * φ y = φ Y * (v : P)
    rw [hDy, ← hYeq, ← hv, mul_assoc, Units.inv_mul, mul_one]
  have hSize : glNorm (leftRegularUnitMatrix eB vE) ≤ M * B := by
    apply glNorm_le
    · exact hNorm (v : P) B (zero_le_one.trans hB) fun i j k => (hvNorm i j k).1
    · change ∀ j k, ‖leftRegularMatrix eB (e.symm ((v⁻¹ : Pˣ) : P)) j k‖ ≤ M * B
      exact hNorm ((v⁻¹ : Pˣ) : P) B (zero_le_one.trans hB) fun i j k => (hvNorm i j k).2
  obtain ⟨h, hh, hHeight⟩ := hDesc y Y (M * B) (one_le_mul_of_one_le_of_one_le hM hB)
    vE hInter hSize
  refine ⟨h, by rw [hh, mul_assoc, Units.mul_inv, mul_one], ?_⟩
  let q := max 1 ‖adjointEta F y‖⁻¹
  have hq : 1 ≤ q := le_max_left _ _
  have hBound : M * B ≤ R₁ * q ^ s := by
    have hNormEta : ‖adjointEta E D‖ = ‖adjointEta F y‖ := by rw [hEta, norm_algebraMap']
    have hPow : max 1 (R ^ (N + 1) / ‖adjointEta E D‖) ≤ R ^ (N + 1) * q := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hq
      · rw [hNormEta, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg (zero_le_one.trans hR) _)
    calc
      _ ≤ M * (R ^ (N + 1) * q) ^ s := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hPow _) (zero_le_one.trans hM)
      _ = _ := by rw [mul_pow, ← mul_assoc, show M * (R ^ (N + 1)) ^ s = R₁ from rfl]
  change glNorm (leftRegularUnitMatrix b h) ≤ C₀ * R₁ ^ (2 * n) * q ^ (s * (2 * n))
  calc
    _ ≤ C₀ * (M * B * (M * B)) ^ n := hHeight
    _ ≤ C₀ * (R₁ * q ^ s * (R₁ * q ^ s)) ^ n := by
      have h0 := zero_le_one.trans (one_le_mul_of_one_le_of_one_le hM hB)
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC₀)
      apply pow_le_pow_left₀ (mul_nonneg h0 h0)
      exact mul_le_mul hBound hBound h0 (h0.trans hBound)
    _ = _ := by
      rw [← pow_two (R₁ * q ^ s), ← pow_mul, mul_pow, ← pow_mul, mul_assoc]

end Langlands.HarmonicAnalysis.UnitConjugation
