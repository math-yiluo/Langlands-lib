import Langlands.Covering.KazhdanPatterson.KPComplexLongIntertwining
import Langlands.Global.RankinSelberg.ComplexModulusOpenCell

/-!
# The long intertwining integral at the long Weyl element

The value at `w₀` of the long intertwining integral of a vector `f` of the exceptional principal
series is `∫_N f(uᵀ) du`, and this is the Jacquet integral `Λ_{m+1}(f)` computed in stages along
the maximal parabolic subgroups (`ComplexJacquetDual.jacquet`). The Library's nonvanishing theorem
for `Λ` then gives a `U(m+1)`-finite vector whose long intertwining integral is not zero.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean
open Langlands.Archimedean.ComplexMaximalParabolicIntegration (chartGL iotaGL iotaGL_val JGL_val Jmat)
open Langlands.Archimedean.ComplexPartialJacquet (jacquetStep)
open Langlands.Archimedean.ComplexJacquetDual (jacquet)
open Langlands.Archimedean.ComplexStrictLanglandsQuotient (complexPositionCharacter_phase)
open Langlands.GeneralLinear (upperUnipotent weylLong weylLong_mul_self)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure rowMeasure)
open Langlands.Shahidi (lastColumnUpper upperLeftUnipotent unipotentProduct unipotentProductMeasure
  integrable_unipotentProductMeasure_iff integral_unipotentProductMeasure)
open Global.RankinSelbergGlobal.ComplexModulusOpenCell (groupTranspose groupTranspose_val
  groupTranspose_mul)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar entryHaar_sigmaFinite
  transposeReflection transposeReflection_eq measurePreserving_transposeReflection
  unipotentProductMeasure_entryHaar)

local instance jacquetComparisonNMeasurable (m : ℕ) : MeasurableSpace (upperUnipotent m ℂ) :=
  borel _
local instance jacquetComparisonNBorel (m : ℕ) : BorelSpace (upperUnipotent m ℂ) := ⟨rfl⟩

/-! ## The staged Jacquet integral as an integral over transposed unipotent matrices -/

theorem rowMeasure_lebesgueHaar (m : ℕ) :
    rowMeasure lebesgueHaar m = (volume : Measure (Fin m → ℂ)) := by
  rw [volume_pi]
  rfl

private theorem groupTranspose_lastColumn {m : ℕ} (v : Fin m → ℂ) :
    groupTranspose (lastColumnUpper v).val = chartGL v := by
  apply Units.ext
  rw [groupTranspose_val, chartGL, JGL_val]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Jmat, lastColumnUpper, Matrix.transpose_apply, Matrix.one_apply, Fin.castSucc_ne_last,
      eq_comm]

private theorem groupTranspose_upperLeft {m : ℕ} (u : upperUnipotent m ℂ) :
    groupTranspose (upperLeftUnipotent u).val = iotaGL (groupTranspose u.val) := by
  apply Units.ext
  rw [groupTranspose_val, iotaGL_val, groupTranspose_val]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- The transpose of `n(u, v) = ι(u) · (1 + v e_{·,m+1})` is `J(v) ι(uᵀ)`. -/
theorem groupTranspose_unipotentProduct {m : ℕ} (u : upperUnipotent m ℂ) (v : Fin m → ℂ) :
    groupTranspose (unipotentProduct (u, v)).val = chartGL v * iotaGL (groupTranspose u.val) := by
  change groupTranspose ((upperLeftUnipotent u).val * (lastColumnUpper v).val) = _
  rw [groupTranspose_mul, groupTranspose_lastColumn, groupTranspose_upperLeft]

private theorem entryHaar_zero_univ : entryHaar lebesgueHaar 0 Set.univ = 1 := by
  let : IsEmpty (Langlands.GeneralLinear.UpperEntryPair 0) := ⟨fun p => Fin.elim0 p.1.1⟩
  rw [entryHaar, Measure.map_apply
      (Langlands.GeneralLinear.upperEntryCoordinates (K := ℂ) 0).symm.measurable MeasurableSet.univ,
    Set.preimage_univ, Langlands.GeneralLinear.upperEntryProductMeasure, Measure.pi_univ,
    Finset.prod_of_isEmpty]

/-- The staged Jacquet integral `Λ_n(F)` is the integral of `F` over the transposed upper
unipotent matrices, for the entry-product Lebesgue measure, whenever this integral converges
absolutely. -/
theorem jacquet_eq_integral : ∀ (n : ℕ) (F : Langlands.GeneralLinear n ℂ → ℂ),
    Integrable (fun u : upperUnipotent n ℂ => F (groupTranspose u.val)) (entryHaar lebesgueHaar n) →
    jacquet n F = ∫ u, F (groupTranspose u.val) ∂entryHaar lebesgueHaar n
  | 0, F, _ => by
      have hconst : (fun u : upperUnipotent 0 ℂ => F (groupTranspose u.val)) = fun _ => F 1 :=
        funext fun u => congrArg F (Units.ext (Subsingleton.elim _ _))
      rw [hconst, integral_const, Measure.real, entryHaar_zero_univ, ENNReal.toReal_one, one_smul]
      rfl
  | m + 1, F, hF => by
      have : SigmaFinite (entryHaar lebesgueHaar m) := entryHaar_sigmaFinite lebesgueHaar m
      let Ψ : upperUnipotent m ℂ × (Fin m → ℂ) → ℂ := fun p =>
        F (chartGL p.2 * iotaGL (groupTranspose p.1.val))
      have hm : entryHaar lebesgueHaar (m + 1) =
          unipotentProductMeasure (entryHaar lebesgueHaar m) volume := by
        rw [← rowMeasure_lebesgueHaar, unipotentProductMeasure_entryHaar]
      have hΨ (p : upperUnipotent m ℂ × (Fin m → ℂ)) :
          F (groupTranspose (unipotentProduct p).val) = Ψ p := by
        rcases p with ⟨u, v⟩
        exact congrArg F (groupTranspose_unipotentProduct u v)
      have hi : Integrable Ψ ((entryHaar lebesgueHaar m).prod volume) := by
        rw [hm] at hF
        exact ((integrable_unipotentProductMeasure_iff _ _ _).mp hF).congr (ae_of_all _ hΨ)
      change jacquet m (jacquetStep F) = _
      rw [jacquet_eq_integral m (jacquetStep F) hi.integral_prod_left, hm,
        integral_unipotentProductMeasure, integral_congr_ae (ae_of_all _ hΨ), integral_prod _ hi]
      rfl

/-! ## The long intertwining integral at `w₀` -/

variable {m : ℕ}

/-- Conjugating the antidiagonal reflection of the entries by `w₀` gives the transpose. -/
theorem weylLong_mul_transposeReflection (u : upperUnipotent (m + 1) ℂ) :
    weylLong (m + 1) ℂ * (transposeReflection (m + 1) u).val * weylLong (m + 1) ℂ =
      groupTranspose u.val := by
  set w := weylLong (m + 1) ℂ
  rw [transposeReflection_eq, Whittaker.reflectedUnipotent_val, Subgroup.coe_inv]
  change w * (w * groupTranspose u.val * w) * w = _
  have hw : w * w = 1 := weylLong_mul_self (m + 1) ℂ
  calc
    _ = (w * w) * groupTranspose u.val * (w * w) := by simp only [mul_assoc]
    _ = _ := by rw [hw, one_mul, mul_one]

/-- The long intertwining integral at `w₀`, for the entry-product Lebesgue measure, is the
integral over the transposed upper unipotent matrices. -/
theorem longIntertwining_weylLong (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) :
    kpComplexLongIntertwiningIntegral (entryHaar lebesgueHaar (m + 1)) f (weylLong (m + 1) ℂ) =
      ∫ u, f (groupTranspose u.val) ∂entryHaar lebesgueHaar (m + 1) := by
  have hw : (GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ = weylLong (m + 1) ℂ :=
    GeneralLinear.weylLong_inv (m + 1) ℂ
  simp only [kpComplexLongIntertwiningIntegral, hw]
  rw [← (measurePreserving_transposeReflection lebesgueHaar (m + 1)).integral_comp'
    (fun u => f (weylLong (m + 1) ℂ * u.val * weylLong (m + 1) ℂ))]
  exact integral_congr_ae (ae_of_all _ fun u => congrArg f (weylLong_mul_transposeReflection u))

variable {χ : ℕ → ℂˣ →* ℂˣ} (hχ : ∀ i, Continuous (χ i))

include hχ in
/-- The transposed integrand of a vector of the exceptional principal series is integrable. -/
theorem integrable_groupTranspose {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)))
    {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    Integrable (fun u : upperUnipotent (m + 1) ℂ => f (groupTranspose u.val))
      (entryHaar lebesgueHaar (m + 1)) := by
  have hw : (GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ = weylLong (m + 1) ℂ :=
    GeneralLinear.weylLong_inv (m + 1) ℂ
  have hi := integrable_longIntertwining_entryHaar hχ hn hexc hf (weylLong (m + 1) ℂ)
  simp only [hw] at hi
  refine ((measurePreserving_transposeReflection lebesgueHaar (m + 1)).integrable_comp_of_integrable
    hi).congr (ae_of_all _ fun u => ?_)
  exact congrArg f (weylLong_mul_transposeReflection u)

include hχ in
/-- The long intertwining integral at `w₀` of a vector of the exceptional principal series is
its staged Jacquet integral `Λ_{m+1}`. -/
theorem longIntertwining_weylLong_eq_jacquet {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)))
    {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    kpComplexLongIntertwiningIntegral (entryHaar lebesgueHaar (m + 1)) f (weylLong (m + 1) ℂ) =
      jacquet (m + 1) f := by
  rw [longIntertwining_weylLong, jacquet_eq_integral (m + 1) f (integrable_groupTranspose hχ hn hexc hf)]

include hχ in
/-- Some `U(m+1)`-finite vector of the exceptional principal series has nonzero long
intertwining integral at `w₀`. -/
theorem exists_kFinite_longIntertwining_ne_zero {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    ∃ f ∈ kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
        (unitaryCompact ℂ (m + 1)),
      kpComplexLongIntertwiningIntegral (entryHaar lebesgueHaar (m + 1)) f
        (weylLong (m + 1) ℂ) ≠ 0 := by
  have he : ComplexPartialJacquet.IsStrictlyDominant (exponent m χ hχ) (m + 1 - 1) := by
    simpa using isStrictlyDominant_exponent (hχ := hχ) hn hexc
  obtain ⟨f, hf, hne⟩ := ComplexJacquetNonvanishing.exists_jacquet_ne_zero
    isPhasePower_exceptionalData he (complexPositionCharacter_phase _)
  refine ⟨f, hf, ?_⟩
  have hf' : f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) := by
    rw [principalSeries_eq_exceptionalData (hχ := hχ)]
    exact hf.1
  rwa [longIntertwining_weylLong_eq_jacquet hχ hn hexc hf']

end Langlands.KazhdanPatterson.ComplexExceptional
