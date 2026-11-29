import Langlands.Analysis.ProbabilityInvariantInversion
import Langlands.Global.RankinSelberg.RealStandardCompactDirac
import Langlands.Representation.Archimedean.OrthogonalDiracConvolution
import Langlands.Representation.Archimedean.RealBlockPositionData
import Langlands.Representation.Archimedean.RealStandardCompactOrbitSynthesis
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # A polynomial degree bound from the compact Dirac estimate -/

noncomputable section

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean MeasureTheory
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors OrthogonalFinitePolynomial RealPrincipalSeriesHilbert
open Langlands.Global.RankinSelbergGlobal
open scoped BigOperators

universe uE

attribute [local instance] OrthogonalFinitePolynomial.secondCountableTopology_orthogonal

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "V" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "D" n:max R:max => DerivativeSmoothVectors (matrixModel ℝ n) R
local notation:max "ε" n:max R:max => derivativeCLM (matrixModel ℝ n) R []

private def positionCharacterUnit (ds : List RealBlock) (i : ℕ) : ℝˣ →* ℂˣ where
  toFun x := Units.mk0 (realPositionCharacter ds i x) (by
    rw [RealBlockPosition.realPositionCharacter_eq_charFun]
    exact RealJacquetFrobenius.charFun_ne_zero _ _ x.ne_zero)
  map_one' := by
    apply Units.ext
    change realPositionCharacter ds i 1 = 1
    rw [RealBlockPosition.realPositionCharacter_eq_charFun, Units.val_one,
      RealJacquetFrobenius.charFun_one]
  map_mul' x y := by
    apply Units.ext
    change realPositionCharacter ds i (x * y) =
      realPositionCharacter ds i x * realPositionCharacter ds i y
    simp only [RealBlockPosition.realPositionCharacter_eq_charFun, Units.val_mul,
      RealJacquetFrobenius.charFun_mul]

private def compactSignCharacter (n : ℕ) (ds : List RealBlock) : (Fin n → ℤˣ) →* ℂˣ where
  toFun a := ∏ i : Fin n, positionCharacterUnit ds i (RealStandardCompactDirac.signUnit (a i))
  map_one' := by simp
  map_mul' a b := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

private theorem coe_compactSignCharacter {n : ℕ} (ds : List RealBlock) (a : Fin n → ℤˣ) :
    (compactSignCharacter n ds a : ℂ) = RealStandardCompactDirac.signCharacter ds a := by
  change (Units.coeHom ℂ) (∏ i : Fin n, positionCharacterUnit ds i
    (RealStandardCompactDirac.signUnit (a i))) = _
  rw [map_prod]
  rfl

/-- A polynomial scale makes a power-decaying error times squared degree at most one half. -/
theorem exists_polynomial_scale {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) :
    ∃ (T : ℝ) (k : ℕ), 0 < T ∧ ∀ N : ℕ,
      1 ≤ T * (1 + (N : ℝ)) ^ k ∧
      H * (T * (1 + (N : ℝ)) ^ k) ^ (-δ) * (1 + (N : ℝ)) ^ 2 ≤ 1 / 2 := by
  obtain ⟨q, hq⟩ := exists_nat_ge δ⁻¹
  let S := 2 * H + 1
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hqδ : 1 ≤ (q : ℝ) * δ := by
    calc
      1 = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
      _ ≤ (q : ℝ) * δ := mul_le_mul_of_nonneg_right hq hδ.le
  refine ⟨S ^ q, 2 * q, by positivity, fun N => ?_⟩
  let p := 1 + (N : ℝ)
  have hp : 1 ≤ p := le_add_of_nonneg_right (Nat.cast_nonneg N)
  let U := S * p ^ 2
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hS (one_le_pow₀ hp)
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  change 1 ≤ S ^ q * p ^ (2 * q) ∧ H * (S ^ q * p ^ (2 * q)) ^ (-δ) * p ^ 2 ≤ 1 / 2
  rw [pow_mul, ← mul_pow]
  have ht : 1 ≤ U ^ q := one_le_pow₀ hU
  have htpow : U ≤ (U ^ q) ^ δ := calc
    U = U ^ (1 : ℝ) := (Real.rpow_one U).symm
    _ ≤ U ^ ((q : ℝ) * δ) := Real.rpow_le_rpow_of_exponent_le hU hqδ
    _ = (U ^ q) ^ δ := by rw [Real.rpow_mul hUpos.le, Real.rpow_natCast]
  refine ⟨ht, ?_⟩
  rw [Real.rpow_neg (by positivity)]
  have hpowpos : 0 < (U ^ q) ^ δ := Real.rpow_pos_of_pos (by positivity) _
  calc
    _ = (H * p ^ 2) / ((U ^ q) ^ δ) := by ring
    _ ≤ 1 / 2 := (div_le_iff₀ hpowpos).mpr (by
      have hZ : 2 * (H * p ^ 2) ≤ (U ^ q) ^ δ := calc
        _ ≤ U := by dsimp [U, S]; nlinarith [sq_nonneg p]
        _ ≤ _ := htpow
      linarith)

/-- The quantitative Dirac estimate for scalar real principal series gives a polynomial
in the entry degree bounding every compact and Lie intertwiner into Banach smooth vectors. -/
def RealPrincipalSeriesDegreeBoundStatement : Prop :=
  RealStandardCompactDirac.RealStandardCompactDiracStatement →
  ∀ (r : ℕ) (cs : List RealCharacterData), cs.length = r + 1 →
    ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (R : G (r + 1) →* (E →L[ℂ] E))
      (f : V (r + 1) (cs.map RealBlock.character) →ₗ[ℂ] D (r + 1) R),
      IsContinuousRepresentation R →
      IsSmoothGKIntertwiner ℝ (r + 1) R (realStandardRep (r + 1) (cs.map RealBlock.character))
        (realStandardLie (r + 1) (cs.map RealBlock.character)) f →
      ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
        ∀ (N : ℕ) (v : V (r + 1) (cs.map RealBlock.character)),
          compactFiniteProfile (cs.map RealBlock.character) v ∈ continuousDegree (r + 1) N →
          ‖ε (r + 1) R (f v)‖ ≤ C * (1 + (N : ℝ)) ^ d *
            ‖compactFiniteProfile (cs.map RealBlock.character) v‖

set_option maxHeartbeats 1500000 in
theorem realPrincipalSeriesDegreeBound : RealPrincipalSeriesDegreeBoundStatement.{uE} := by
  intro hDirac r cs hcs E _ _ _ R f hR hf
  classical
  let n := r + 1
  let ds := cs.map RealBlock.character
  let μ := haarOrthogonal n
  let : μ.IsInvInvariant := Langlands.Analysis.probabilityInvariantInversion (O n) μ
  let P := compactFiniteProfile (n := n) ds
  let χ := compactSignCharacter n ds
  let s := RealStandardCompactDirac.signMatrix (n := n)
  obtain ⟨ξ₀, hξ, B, δ, e, hB, hδ, a, b, hab⟩ := hDirac r cs hcs
  let ξ : V n ds := ⟨ξ₀.val, ξ₀.property, hξ⟩
  obtain ⟨A, d, hA, hS⟩ := realStandardCompactOrbitSynthesis n ds μ E R f hR hf
  obtain ⟨K, hK, hconv⟩ := orthogonalDiracConvolution.{0} n
  obtain ⟨T, k, hT, hscale⟩ := exists_polynomial_scale (mul_pos hB hK) hδ
  let q := e * d + e
  let F := ‖ε n R (f ξ)‖
  refine ⟨2 * A * B ^ d * B * F * T ^ q, k * q, by positivity, fun N v hv => ?_⟩
  let p := 1 + (N : ℝ)
  let t := T * p ^ k
  obtain ⟨ht, hsmall⟩ := hscale N
  let g : G n := Iwasawa.diagonalUnits (a t)
  let κ := translatedSeedProfile ds (b t) g ξ
  obtain ⟨-, hg, hb, htest⟩ := hab t ht
  have hg₀ : 0 ≤ unitHeight g := zero_le_one.trans (one_le_unitHeight g)
  have hκeq : κ = RealStandardCompactDirac.compactFunction ds (b t) g ξ₀ := rfl
  have hcov (w : V n ds) (x : Fin n → ℤˣ) (y : O n) :
      P w (s x * y) = (χ x : ℂ) * P w y := by
    rw [coe_compactSignCharacter]
    exact RealStandardCompactDirac.compactRestriction_signMatrix_mul ds ⟨w.val, w.property.1⟩ x y
  have hκ (x : Fin n → ℤˣ) (y : O n) : κ (s x * y) = (χ x : ℂ) * κ y := by
    rw [hκeq, coe_compactSignCharacter]
    simp only [RealStandardCompactDirac.compactFunction_apply]
    let w := RealStandardCompactBanach.translate ds g ξ₀
    change b t * RealStandardCompactBanach.compactRestriction ds w (s x * y) =
      RealStandardCompactDirac.signCharacter ds x *
      (b t * RealStandardCompactBanach.compactRestriction ds w y)
    rw [RealStandardCompactDirac.compactRestriction_signMatrix_mul]
    ring
  let Q := LinearMap.range P ⊓ continuousDegree n N
  let inclusion : Q →ₗ[ℂ] continuousDegree n N := Submodule.inclusion inf_le_right
  have hincl : Function.Injective inclusion := Submodule.inclusion_injective _
  let : FiniteDimensional ℂ Q := FiniteDimensional.of_injective inclusion hincl
  let L := leftConvolution μ κ
  have hL {u : C(O n, ℂ)} (hu : u ∈ Q) : L u ∈ Q := by
    obtain ⟨w, rfl⟩ := hu.1
    obtain ⟨z, hz, -⟩ := hS (b t) g ξ w
    exact ⟨⟨z, hz⟩, leftConvolution_mem_inputDegree μ κ hu.2⟩
  let J : Q →ₗ[ℂ] Q := L.toLinearMap.restrict fun _ hu => hL hu
  have herr (u : Q) : ‖J u - u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    obtain ⟨w, hw⟩ := u.property.1
    have hs := hconv μ (Fin n → ℤˣ) s χ κ (B * t ^ (-δ)) (by positivity) hκ
      (fun ψ l hψ hl hs => by
        rw [hκeq]
        apply htest ψ l _ hl hs
        intro x y
        have he := hψ x y
        change ψ (s x * y) = (compactSignCharacter n ds x : ℂ)⁻¹ * ψ y at he
        rw [coe_compactSignCharacter] at he
        exact he)
      N u.val (mem_continuousDegree.mp u.property.2) (hw ▸ hcov w)
    change ‖L u.val - u.val‖ ≤ _
    calc
      _ ≤ B * t ^ (-δ) * K * p ^ 2 * ‖u.val‖ := hs
      _ = (B * K * t ^ (-δ) * p ^ 2) * ‖u.val‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hinverse (u : Q) : ‖u‖ ≤ 2 * ‖J u‖ := by
    have htri : ‖u‖ ≤ ‖J u‖ + ‖J u - u‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (J u) (J u - u)
    linarith [herr u]
  have hJzero (u : Q) (hu : J u = 0) : u = 0 := by
    have hu' := hinverse u
    rw [hu, norm_zero, mul_zero, norm_le_zero_iff] at hu'
    exact hu'
  have hJ : Function.Surjective J := LinearMap.injective_iff_surjective.mp (by
    intro u w huw
    apply sub_eq_zero.mp
    exact hJzero (u - w) (by rw [map_sub, huw, sub_self]))
  let y : Q := ⟨P v, ⟨⟨v, rfl⟩, hv⟩⟩
  obtain ⟨u, hu⟩ := hJ y
  obtain ⟨w, hw⟩ := u.property.1
  obtain ⟨z, hz, hzf⟩ := hS (b t) g ξ w
  have hzv : z = v := injective_compactFiniteProfile ds (by
    have hu' := congrArg Subtype.val hu
    change L u.val = P v at hu'
    change P z = L (P w) at hz
    rw [hz, hw, hu'])
  have hwn : ‖P w‖ ≤ 2 * ‖P v‖ := by
    have h := hinverse u
    rw [hu] at h
    exact hw ▸ h
  rw [hzv] at hzf
  calc
    _ ≤ A * unitHeight g ^ d * (‖b t‖ * F) * ‖P w‖ := hzf
    _ ≤ A * (B * t ^ e) ^ d * ((B * t ^ e) * F) * (2 * ‖P v‖) := by
      gcongr
    _ = 2 * A * B ^ d * B * F * t ^ q * ‖P v‖ := by
      dsimp only [q]
      rw [mul_pow (B : ℝ), ← pow_mul t, pow_add t]
      ring
    _ = (2 * A * B ^ d * B * F * T ^ q) * p ^ (k * q) * ‖P v‖ := by
      dsimp only [t]
      rw [mul_pow T, ← pow_mul p]
      ring

end Langlands.Archimedean
