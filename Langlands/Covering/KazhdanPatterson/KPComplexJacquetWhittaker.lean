import Langlands.Covering.KazhdanPatterson.KPComplexCompactDifferenceDerivative
import Langlands.Covering.KazhdanPatterson.KPComplexExceptionalIntegrable
import Langlands.Covering.KazhdanPatterson.KPComplexPhaseIntegral
import Langlands.Global.RankinSelberg.ComplexSmoothWhittakerMultiplicityOne
import Langlands.Global.RankinSelberg.ComplexJacquetNonzero
import Langlands.Global.RankinSelberg.ComplexJacquetEvaluation
import Langlands.Global.RankinSelberg.ComplexJacquetMultiplicityOne
import Langlands.Global.RankinSelberg.ComplexJacquetChamberIntertwiner
import Langlands.Global.RankinSelberg.ComplexTwoBlockOpenCellIdentity
import Langlands.LocalFactor.ArchimedeanCharacterExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactWords

/-!
# The Jacquet integral on the exceptional principal series of `GL_{m+1}(ℂ)`

For continuous characters `χ 0, …, χ m` of `ℂˣ` satisfying Kazhdan and Patterson's exceptional
condition (for some `n ≥ 1`) and a nontrivial unitary character `ψ` of `ℂ`, the Jacquet integral
`f ↦ ∫_N ψ̄(u) f(w₀⁻¹ u) du` is a nonzero continuous Whittaker functional on the smooth principal
series `V` of `χ`, and every continuous Whittaker functional on `V` is a multiple of it. This is
the last assertion of `KPComplexExceptionalWhittakerStatement` (part (c) of Theorem I.6.5 of
Kazhdan and Patterson).

Writing `ψ = ψ_a` for the scaled standard character, the Jacquet integral for the entry-product Haar
measure is the open-cell integral of the Library with character `-a`. Its right `N`-covariance is
`openCellIntegral_left_mul`, its bound by the supremum on `U(m+1)` comes from the phase-twisted
open-cell integral, and its nonvanishing from the analytically continued Jacquet integral, which
agrees with the open-cell integral in the strictly dominant chamber. Multiplicity one is the
Library's smooth Whittaker multiplicity one theorem for finite-order Whittaker functionals: a
functional bounded by finitely many derivative seminorms on `U(m+1)` is bounded by finitely many
skew-Hermitian derivative seminorms, hence (`KPComplexCompactDifferenceDerivative`) by compact
right differences.
-/

noncomputable section

open MeasureTheory
open scoped NNReal ComplexConjugate Manifold ContDiff Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean.ComplexGramFormula (complexPositionExponent)
open Langlands.Archimedean.ComplexPartialJacquet (IsStrictlyDominant)
open HarmonicAnalysis (AdditiveHaarMeasure UnitaryAdditiveCharacter)
open LocalFactor.Archimedean (ComplexCharacterData complexScaledCharacter
  exists_complexScaledCharacter)
open Global.RankinSelbergGlobal (complexWhittakerCharacter)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)
open Global.RankinSelbergGlobal.ComplexGodementJacquetComparison (openCellIntegral)
open Global.RankinSelbergGlobal.ComplexJacquetChamberIntertwiner (openCellIntegral_left_mul)
open Global.RankinSelbergGlobal.ComplexTwoBlockOpenCellIdentity (complexScaledCharacter_neg)
open Global.RankinSelbergGlobal.ComplexWhittakerSmoothExtension (SmoothStandard compactProfile)
open Global.RankinSelbergGlobal.ComplexWhittakerTranslateExtension (smoothTranslate)
open Global.RankinSelbergGlobal.ComplexSmoothWhittakerMultiplicityOne
  (IsFiniteOrderWhittakerFunctional complexSmoothWhittakerMultiplicityOne)
open Global.RankinSelbergGlobal.ComplexCompactDifferences (displacementProduct)
open Global.RankinSelbergGlobal.ComplexCompactSmoothDifferences (CompactProfileDifferenceBound)

local instance jacquetWhittakerNMeasurable (m : ℕ) :
    MeasurableSpace (GeneralLinear.upperUnipotent m ℂ) := borel _
local instance jacquetWhittakerNBorel (m : ℕ) : BorelSpace (GeneralLinear.upperUnipotent m ℂ) :=
  ⟨rfl⟩

variable {m : ℕ}

local notation "G" => Langlands.GeneralLinear (m + 1) ℂ
local notation "N" => GeneralLinear.upperUnipotent (m + 1) ℂ

/-! ## The character `ψ` as a scaled standard character -/

section Character

variable {ψ : UnitaryAdditiveCharacter ℂ} {a : ℂˣ}

theorem standardCharacter_eq_complexWhittakerCharacter
    (ha : ∀ z, ψ z = complexScaledCharacter a z) (u : N) :
    ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) = complexWhittakerCharacter a u.val := by
  rw [Whittaker.standardCharacter_apply, HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply,
    ha]
  rfl

theorem conj_standardCharacter_eq_complexWhittakerCharacter
    (ha : ∀ z, ψ z = complexScaledCharacter a z) (u : N) :
    conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) =
      complexWhittakerCharacter (-a) u.val := by
  rw [standardCharacter_eq_complexWhittakerCharacter ha, complexWhittakerCharacter,
    complexWhittakerCharacter, complexScaledCharacter_neg]

end Character

/-! ## The Jacquet integral as an open-cell integral -/

/-- The phase `u ↦ ψ̄(∑ᵢ u_{i,i+1})` of the Jacquet integral. -/
def jacquetPhase (ψ : UnitaryAdditiveCharacter ℂ) : UnipotentPhase m :=
  ⟨fun u => conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ),
    continuous_conj_standardCharacter ψ,
    fun u => by rw [Complex.norm_conj, Whittaker.norm_standardCharacter]⟩

/-- For a multiple of the entry-product Haar measure, the Jacquet integral is the phase-twisted
open-cell integral at the identity. -/
theorem jacquetIntegral_smul_entryHaar (ψ : UnitaryAdditiveCharacter ℂ) (ν : AdditiveHaarMeasure ℂ)
    (c : ℝ≥0) (f : G → ℂ) :
    kpComplexJacquetIntegral ψ (c • entryHaar ν (m + 1)) f =
      ((c : ℝ) : ℂ) * phaseIntegral (jacquetPhase ψ) ν f 1 := by
  have hw : (GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ =
      GeneralLinear.weylLong (m + 1) ℂ := GeneralLinear.weylLong_inv (m + 1) ℂ
  simp only [kpComplexJacquetIntegral, phaseIntegral, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, hw, mul_one]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun u => mul_comm _ _)

theorem phaseIntegral_jacquetPhase {ψ : UnitaryAdditiveCharacter ℂ} {a : ℂˣ}
    (ha : ∀ z, ψ z = complexScaledCharacter a z) (ν : AdditiveHaarMeasure ℂ) (f : G → ℂ)
    (g : G) :
    phaseIntegral (jacquetPhase ψ) ν f g = openCellIntegral (-a) (entryHaar ν (m + 1)) f g := by
  unfold phaseIntegral openCellIntegral
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change f _ * conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) = _
  rw [conj_standardCharacter_eq_complexWhittakerCharacter ha]

/-- Right translation by `u ∈ N` multiplies the open-cell integral at the identity by the
character `-a` evaluated at `u`. -/
theorem openCellIntegral_rightTranslation (a : ℂˣ) (ν : AdditiveHaarMeasure ℂ) (f : G → ℂ)
    (u : N) :
    openCellIntegral a (entryHaar ν (m + 1)) (Whittaker.rightTranslation ℂ G u.val f) 1 =
      complexWhittakerCharacter (-a) u.val * openCellIntegral a (entryHaar ν (m + 1)) f 1 := by
  rw [← openCellIntegral_left_mul ν a f u 1, mul_one]
  have h : ∀ v : N, Whittaker.rightTranslation ℂ G u.val f
      (GeneralLinear.weylLong (m + 1) ℂ * v.val * 1) =
        f (GeneralLinear.weylLong (m + 1) ℂ * v.val * u.val) := fun v => by
    change f (GeneralLinear.weylLong (m + 1) ℂ * v.val * 1 * u.val) = _
    rw [mul_one]
  simp only [openCellIntegral, h]

/-! ## Nonvanishing -/

/-- In the strictly dominant chamber the open-cell integral at the identity does not vanish
identically on the standard module. -/
theorem exists_openCellIntegral_ne_zero (a : ℂˣ) (ν : AdditiveHaarMeasure ℂ)
    {ds : List ComplexCharacterData} (hds : ds.length = m + 1)
    (he : IsStrictlyDominant (complexPositionExponent ds) m) :
    ∃ f ∈ complexStandardModule (m + 1) ds, openCellIntegral a (entryHaar ν (m + 1)) f 1 ≠ 0 := by
  obtain ⟨l, p, rfl⟩ := Global.RankinSelbergGlobal.ComplexJacquetMultiplicityOne.exists_characterList ds hds
  have hp : p ∈ Global.RankinSelbergGlobal.ComplexJacquetChamberHolomorphic.chamber m := by
    intro i
    have h : (complexPositionExponent
        (Global.RankinSelbergGlobal.ComplexCompactProfileFamily.characterList l p) (i.succ : ℕ)).re <
        (complexPositionExponent
          (Global.RankinSelbergGlobal.ComplexCompactProfileFamily.characterList l p)
            (i.castSucc : ℕ)).re := he i i.isLt
    simpa only [Global.RankinSelbergGlobal.ComplexCompactProfileFamily.characterList,
      ComplexBlockLanglandsQuotient.complexPositionExponent_ofFn, characterOfParams_exponent]
      using h
  obtain ⟨f, hf⟩ := Global.RankinSelbergGlobal.ComplexJacquetContinuation.complexJacquetNonzero m ν
    a l p
  rw [Global.RankinSelbergGlobal.ComplexJacquetContinuation.continuedJacquet_chamber ν a l p hp f]
    at hf
  exact ⟨f.val, f.2.1, hf⟩

/-! ## Transport to the smooth standard module -/

section Transport

variable {χ : ℕ → ℂˣ →* ℂˣ} (hχ : ∀ i, Continuous (χ i))

/-- The exceptional principal series as the smooth standard module of its character data. -/
def toSmoothStandard :
    principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) ≃ₗ[ℂ]
      SmoothStandard (m + 1) (exceptionalData m χ hχ) :=
  LinearEquiv.ofEq _ _ principalSeries_eq_exceptionalData

/-- A continuous Whittaker functional in the sense of `IsKPComplexContinuousWhittaker` is a
finite-order Whittaker functional on the smooth standard module. -/
theorem isFiniteOrder_of_continuousWhittaker {ψ : UnitaryAdditiveCharacter ℂ} {a : ℂˣ}
    (ha : ∀ z, ψ z = complexScaledCharacter a z)
    {ℓ : principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) →ₗ[ℂ] ℂ}
    (hℓ : IsKPComplexContinuousWhittaker ψ ℓ) :
    IsFiniteOrderWhittakerFunctional a (ℓ ∘ₗ (toSmoothStandard hχ).symm.toLinearMap) := by
  obtain ⟨hcov, S₀, C₀, hbd⟩ := hℓ
  obtain ⟨S, C₁, -, hC₁, hskew, hword⟩ :=
    CompactWords.exists_compactWordBound_finset (fun i z => ((χ i z : ℂˣ) : ℂ)) S₀
  let M : ℝ := ∑ D ∈ S, (D.map fun X => ‖X‖).prod
  have hprod : ∀ D : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      0 ≤ (D.map fun X => ‖X‖).prod := fun D =>
    List.prod_nonneg fun x hx => by
      obtain ⟨X, -, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg X
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun D _ => hprod D
  have hM : ∀ D ∈ S, (D.map fun X => ‖X‖).prod ≤ M := fun D hD =>
    Finset.single_le_sum (f := fun D => (D.map fun X => ‖X‖).prod) (fun D _ => hprod D) hD
  refine ⟨S.sup List.length, max C₀ 0 * C₁ * M, by positivity, fun F R hR => ?_,
    fun F u hu => ?_⟩
  · let f := (toSmoothStandard hχ).symm F
    have hsmooth : ContMDiff (matrixModel ℂ (m + 1)) 𝓘(ℝ, ℂ) ∞ F.val := F.2.1
    have hR' : CompactProfileDifferenceBound (S.sup List.length)
        (fun x : Matrix.unitaryGroup (Fin (m + 1)) ℂ => F.val (Unitary.toUnits x)) R := hR
    have hR0 : 0 ≤ R := by
      have h := hR' [] (Nat.zero_le _) 1
      simp only [displacementProduct, List.map_nil, List.prod_nil, mul_one] at h
      exact (norm_nonneg _).trans h
    have hS : ∀ D ∈ S, ∀ k ∈ unitaryCompact ℂ (m + 1),
        ‖iteratedRightDerivative ℂ D (f : G → ℂ) k‖ ≤ R * M := by
      intro D hD k hk
      have h := norm_iteratedRightDerivative_le_of_differenceBound hsmooth hR' (hskew D hD)
        (Finset.le_sup (f := List.length) hD) ⟨(k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ), hk⟩
      have hk' : Unitary.toUnits
          (⟨(k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ), hk⟩ :
            Matrix.unitaryGroup (Fin (m + 1)) ℂ) = k := Units.ext rfl
      rw [hk'] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hM D hD) hR0)
    have h := hbd f (C₁ * (R * M)) (hword (f : G → ℂ) f.2 (R * M) hS)
    calc ‖(ℓ ∘ₗ (toSmoothStandard hχ).symm.toLinearMap) F‖ = ‖ℓ f‖ := rfl
      _ ≤ C₀ * (C₁ * (R * M)) := h
      _ ≤ max C₀ 0 * (C₁ * (R * M)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max C₀ 0 * C₁ * M * R := by ring
  · have h := hcov ⟨u, hu⟩ ((toSmoothStandard hχ).symm F)
      ((toSmoothStandard hχ).symm (smoothTranslate u F)) rfl
    change ℓ ((toSmoothStandard hχ).symm (smoothTranslate u F)) =
      complexWhittakerCharacter a u * ℓ ((toSmoothStandard hχ).symm F)
    rw [h, standardCharacter_eq_complexWhittakerCharacter ha]

include hχ in
/-- **Multiplicity one.** Every continuous Whittaker functional on the exceptional principal
series is a multiple of any nonzero one. -/
theorem eq_smul_of_continuousWhittaker {ψ : UnitaryAdditiveCharacter ℂ}
    {jac ℓ : principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) →ₗ[ℂ] ℂ}
    (hjac : IsKPComplexContinuousWhittaker ψ jac) (hne : jac ≠ 0)
    (hℓ : IsKPComplexContinuousWhittaker ψ ℓ) : ∃ c : ℂ, ℓ = c • jac := by
  obtain ⟨a, ha⟩ := exists_complexScaledCharacter ψ
  let e := toSmoothStandard (m := m) hχ
  have hback : ∀ (L : principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) →ₗ[ℂ] ℂ) f,
      (L ∘ₗ e.symm.toLinearMap) (e f) = L f := fun L f => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨c, hc⟩ := complexSmoothWhittakerMultiplicityOne m (exceptionalData m χ hχ) a _ _
    (isFiniteOrder_of_continuousWhittaker hχ ha hℓ)
    (isFiniteOrder_of_continuousWhittaker hχ ha hjac) (by
      intro h
      refine hne (LinearMap.ext fun f => ?_)
      have h' := LinearMap.congr_fun h (e f)
      rwa [hback, LinearMap.zero_apply] at h')
  refine ⟨c, LinearMap.ext fun f => ?_⟩
  have h' := LinearMap.congr_fun hc (e f)
  rwa [hback, LinearMap.smul_apply, hback] at h'

end Transport

/-! ## The Jacquet functional -/

/-- The Jacquet integral as a linear functional on a space of functions on which it converges
absolutely. -/
def jacquetLinear (ψ : UnitaryAdditiveCharacter ℂ) (μ : Measure N)
    (V : Submodule ℂ (G → ℂ))
    (hV : ∀ f ∈ V, Integrable (fun u : N => conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) *
      f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ * (u : G))) μ) :
    V →ₗ[ℂ] ℂ where
  toFun f := kpComplexJacquetIntegral ψ μ f
  map_add' f g := by
    simp only [kpComplexJacquetIntegral, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (hV f f.2) (hV g g.2)
  map_smul' c f := by
    simp only [kpComplexJacquetIntegral, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)

variable {χ : ℕ → ℂˣ →* ℂˣ} (hχ : ∀ i, Continuous (χ i))

include hχ in
/-- The Jacquet integral on the exceptional principal series converges absolutely and is a nonzero
continuous Whittaker functional, of which every continuous Whittaker functional is a multiple (the
last assertion of `KPComplexExceptionalWhittakerStatement`). -/
theorem jacquetWhittaker {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      ∀ ψ : UnitaryAdditiveCharacter ℂ,
        (∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
          Integrable (fun u : GeneralLinear.upperUnipotent (m + 1) ℂ =>
            conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) *
              f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
                (u : Langlands.GeneralLinear (m + 1) ℂ))) μ) ∧
        ∃ jac : principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) →ₗ[ℂ] ℂ,
          (∀ f, jac f = kpComplexJacquetIntegral ψ μ f) ∧
          IsKPComplexContinuousWhittaker ψ jac ∧ jac ≠ 0 ∧
          ∀ ℓ, IsKPComplexContinuousWhittaker ψ ℓ → ∃ c : ℂ, ℓ = c • jac := by
  intro μ hμ ψ
  have hint := integrable_jacquet hχ hn hexc ψ μ hμ
  refine ⟨hint, ?_⟩
  have he := isStrictlyDominant_exponent (hχ := hχ) hn hexc
  obtain ⟨c, hc, rfl⟩ := exists_eq_smul_entryHaar (m := m) lebesgueHaar μ hμ
  obtain ⟨a, ha⟩ := exists_complexScaledCharacter ψ
  let jac := jacquetLinear ψ _ _ hint
  have hjacP : ∀ f, jac f =
      ((c : ℝ) : ℂ) * phaseIntegral (jacquetPhase ψ) lebesgueHaar (f : G → ℂ) 1 :=
    fun f => jacquetIntegral_smul_entryHaar ψ lebesgueHaar c (f : G → ℂ)
  have hjac : ∀ f, jac f = ((c : ℝ) : ℂ) *
      openCellIntegral (-a) (entryHaar lebesgueHaar (m + 1)) (f : G → ℂ) 1 := fun f => by
    rw [hjacP, phaseIntegral_jacquetPhase ha]
  have hcont : IsKPComplexContinuousWhittaker ψ jac := by
    refine ⟨fun u f f' hf' => ?_, ?_⟩
    · rw [hjac, hjac, hf', openCellIntegral_rightTranslation, neg_neg,
        ← standardCharacter_eq_complexWhittakerCharacter ha]
      ring
    · obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_phaseIntegral_le lebesgueHaar
        (exceptionalData m χ hχ) (jacquetPhase ψ) he
      refine ⟨{[]}, (c : ℝ) * C₀, fun f B hB => ?_⟩
      have hf : (f : G → ℂ) ∈ complexStandardModule (m + 1) (exceptionalData m χ hχ) := by
        rw [← principalSeries_eq_exceptionalData (hχ := hχ)]
        exact f.2
      have hK : ∀ k : unitaryCompact ℂ (m + 1), ‖(f : G → ℂ) (k.val * 1)‖ ≤ B := fun k => by
        rw [mul_one]
        exact hB [] (Finset.mem_singleton_self _) k.val k.2
      rw [hjacP, norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg c), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbd _ hf 1 B hK) c.2
  have hne : jac ≠ 0 := by
    obtain ⟨f₀, hf₀, hne₀⟩ := exists_openCellIntegral_ne_zero (m := m) (-a) lebesgueHaar
      (length_exceptionalData (hχ := hχ)) he
    have hf₀' : f₀ ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) := by
      rw [principalSeries_eq_exceptionalData (hχ := hχ)]
      exact hf₀
    intro h
    have h' := LinearMap.congr_fun h ⟨f₀, hf₀'⟩
    rw [hjac, LinearMap.zero_apply] at h'
    have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc.ne')
    exact hne₀ ((mul_eq_zero.mp h').resolve_left hc')
  exact ⟨jac, fun f => rfl, hcont, hne, fun ℓ hℓ => eq_smul_of_continuousWhittaker hχ hcont hne hℓ⟩

end Langlands.KazhdanPatterson.ComplexExceptional
