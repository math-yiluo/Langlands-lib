import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension
import Langlands.Representation.Archimedean.ComplexUnitaryCompactChart
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonStrictIntegral

/-! # Compact row vectors for complex principal series of rank two -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean BlockShape
open ComplexPrincipalSeriesExtension ComplexGramFormula
open ComplexExponentDeformation (shiftCharacter)

/-- On `U(2)`, the determinant character of weight `w` times the `m`th power of entry `(r, 0)`. -/
def complexRankOneRowPower (w : ℤ) (m : ℕ) (r : Fin 2)
    (k : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  (k : Matrix (Fin 2) (Fin 2) ℂ).det ^ w * ((k : Matrix (Fin 2) (Fin 2) ℂ) r 0) ^ m

theorem complexRankOneRowPower_nonzero (w : ℤ) (m : ℕ) (r : Fin 2) :
    ∃ k, complexRankOneRowPower w m r k ≠ 0 := by
  fin_cases r
  · exact ⟨1, by simp [complexRankOneRowPower]⟩
  · refine ⟨ComplexUnitary.chartCompact 0, ?_⟩
    rw [complexRankOneRowPower, ComplexUnitary.chartCompact_det, one_zpow, one_mul,
      ComplexUnitary.chartCompact_val]
    change (1 / (ComplexUnitary.chartRadius 0 : ℂ)) ^ m ≠ 0
    exact pow_ne_zero _ (div_ne_zero one_ne_zero
      (Complex.ofReal_ne_zero.mpr (ComplexUnitary.chartRadius_pos 0).ne'))

private theorem complexRankOneRowPower_continuous (w : ℤ) (m : ℕ) (r : Fin 2) :
    Continuous (complexRankOneRowPower w m r) := by
  have hdet : Continuous fun k : Matrix.unitaryGroup (Fin 2) ℂ =>
      (k : Matrix (Fin 2) (Fin 2) ℂ).det := by
    exact (contDiff_det_of_entries id contDiff_entry).continuous.comp continuous_subtype_val
  have hpow : Continuous fun k : Matrix.unitaryGroup (Fin 2) ℂ =>
      (k : Matrix (Fin 2) (Fin 2) ℂ).det ^ w := by
    apply continuous_iff_continuousAt.mpr
    intro k
    have hne : (k : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
      GLTwoModel.det_ne_zero (Unitary.toUnits k)
    exact (continuousAt_zpow₀ _ w (Or.inl hne)).comp
      (f := fun k : Matrix.unitaryGroup (Fin 2) ℂ => (k : Matrix (Fin 2) (Fin 2) ℂ).det)
      hdet.continuousAt
  exact hpow.mul (((contDiff_entry r 0).continuous.comp continuous_subtype_val).pow m)

private theorem complexRankOneRowPower_finite (w : ℤ) (m : ℕ) (r : Fin 2) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Matrix.unitaryGroup (Fin 2) ℂ =>
        fun x => complexRankOneRowPower w m r (x * k))) := by
  let G := Langlands.GeneralLinear 2 ℂ
  let K := unitaryCompact ℂ 2
  let d (g : G) : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ).det ^ w
  let f : G → ℂ := d * entryFn (RingHom.id ℂ) r 0 ^ m
  have hd : d ∈ kFiniteSubalgebra K := by
    have : FiniteDimensional ℂ (Submodule.span ℂ {d}) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    apply mem_kFiniteSubalgebra_of_le K (Submodule.span ℂ {d})
    intro k _
    have hk : Whittaker.rightTranslation ℂ G k d = d k • d := by
      funext g
      change d (g * k) = d k * d g
      rw [show d (g * k) = (d g) * (d k) from by
        unfold d
        rw [Units.val_mul, Matrix.det_mul, mul_zpow], mul_comm]
    rw [hk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ G) K :=
    (mem_kFiniteSubalgebra_iff K f).mp
      (Subalgebra.mul_mem _ hd (Subalgebra.pow_mem _ (entryFn_mem _ _ _) _))
  rw [mem_kFiniteVectors_iff] at hf
  let W := Submodule.span ℂ (Set.range fun k : K =>
    Whittaker.rightTranslation ℂ G (k : G) f)
  have : FiniteDimensional ℂ W := hf
  let R : (G → ℂ) →ₗ[ℂ] (Matrix.unitaryGroup (Fin 2) ℂ → ℂ) :=
    LinearMap.funLeft ℂ ℂ Unitary.toUnits
  apply Submodule.finiteDimensional_of_le (S₂ := W.map R)
  apply Submodule.span_le.mpr
  rintro _ ⟨U, rfl⟩
  let k : K := ⟨Unitary.toUnits U, U.2⟩
  refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  funext x
  change f (Unitary.toUnits x * Unitary.toUnits U) = complexRankOneRowPower w m r (x * U)
  rw [← map_mul]
  rfl

private theorem complexRankOneRowPower_phase (w : ℤ) (m : ℕ) (r : Fin 2)
    (a : Fin 2 → ℂˣ) (k : Matrix.unitaryGroup (Fin 2) ℂ) :
    complexRankOneRowPower w m r (phaseMatrix a * k) =
      (((phaseUnit (a 0) : ℂˣ) : ℂ) ^ (w + if (0 : Fin 2) = r then (m : ℤ) else 0) *
        ((phaseUnit (a 1) : ℂˣ) : ℂ) ^ (w + if (1 : Fin 2) = r then (m : ℤ) else 0)) *
        complexRankOneRowPower w m r k := by
  let z : Fin 2 → ℂ := fun i => (phaseUnit (a i) : ℂˣ)
  let M := (k : Matrix (Fin 2) (Fin 2) ℂ)
  change (Matrix.diagonal z * M).det ^ w * (Matrix.diagonal z * M) r 0 ^ m =
    (z 0 ^ _ * z 1 ^ _) * (M.det ^ w * M r 0 ^ m)
  rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, mul_zpow, mul_zpow,
    Matrix.diagonal_mul, mul_pow]
  have h0 : z 0 ≠ 0 := (phaseUnit (a 0)).ne_zero
  have h1 : z 1 ≠ 0 := (phaseUnit (a 1)).ne_zero
  fin_cases r
  · change (z 0 ^ w * z 1 ^ w) * M.det ^ w * (z 0 ^ m * M 0 0 ^ m) =
      (z 0 ^ (w + (m : ℤ)) * z 1 ^ (w + 0)) * (M.det ^ w * M 0 0 ^ m)
    rw [add_zero, zpow_add₀ h0, zpow_natCast]
    ring
  · change (z 0 ^ w * z 1 ^ w) * M.det ^ w * (z 1 ^ m * M 1 0 ^ m) =
      (z 0 ^ (w + 0) * z 1 ^ (w + (m : ℤ))) * (M.det ^ w * M 1 0 ^ m)
    rw [add_zero, zpow_add₀ h1, zpow_natCast]
    ring

/-- A compact row power extends to a finite vector of the two-character induction when the
two angular weights equal `w`, with an extra `m` at the selected row. -/
def ComplexRankOneRowVectorStatement : Prop :=
  ∀ (π : Blocks ℂ (singletons 2)) (d : Fin 2 → ComplexCharacterData),
    (∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1) →
    (∀ a, (fun g => (complexSingletonChar d a g : ℂ)) ∈ (π a).space) →
    ∀ (w : ℤ) (m : ℕ) (r : Fin 2),
      (∀ a, (d a).weight = w + if a = r then (m : ℤ) else 0) →
      ∀ s, ∃ f : inducedKFinite π s, ∀ k : Matrix.unitaryGroup (Fin 2) ℂ,
        f.val (Unitary.toUnits k) = complexRankOneRowPower w m r k

theorem exists_complexRankOneRowVector : ComplexRankOneRowVectorStatement := by
  intro π d hχ hmem w m r hw s
  let x := shiftCharacter (d 0) (s 0)
  let y := shiftCharacter (d 1) (s 1)
  have hs : complexSingletonStandardParameters d s = [x, y] := by
    simp [complexSingletonStandardParameters, List.ofFn_succ, x, y]
  have hφ (a : Fin 2 → ℂˣ) (k : Matrix.unitaryGroup (Fin 2) ℂ) :
      complexRankOneRowPower w m r (phaseMatrix a * k) =
        principalSeriesCharacter ℂ 2 (complexPositionCharacter [x, y])
          (fun i => phaseUnit (a i)) * complexRankOneRowPower w m r k := by
    rw [GLTwoKFinite.psc_two, GLTwoKFinite.unitChar_of_norm_eq_one _ _ (norm_phaseUnit (a 0)),
      GLTwoKFinite.unitChar_of_norm_eq_one _ _ (norm_phaseUnit (a 1))]
    change _ = (((phaseUnit (a 0) : ℂˣ) : ℂ) ^ (d 0).weight *
      ((phaseUnit (a 1) : ℂˣ) : ℂ) ^ (d 1).weight) * _
    rw [hw 0, hw 1]
    exact complexRankOneRowPower_phase w m r a k
  obtain ⟨f, hf, he⟩ := complexPrincipalSeriesExtension 2 [x, y] (complexRankOneRowPower w m r)
    (complexRankOneRowPower_continuous w m r) (complexRankOneRowPower_finite w m r) hφ
  rw [← hs, ← inducedKFinite_complexSingletons_eq_standard d hχ hmem s] at hf
  exact ⟨⟨f, hf⟩, he⟩

end Langlands.NormalizedIntertwining.Archimedean
