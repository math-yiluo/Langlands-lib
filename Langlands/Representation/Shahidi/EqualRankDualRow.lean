import Langlands.Representation.Shahidi.EqualRankNormalizedLastRow
import Langlands.Representation.Shahidi.EqualRankKirillovTest
import Langlands.Representation.RankinSelberg.EqualRankContinuationFamily
import Langlands.Representation.RankinSelberg.TwoBlockDominantEqualGammaFamilies
import Langlands.Representation.RankinSelberg.TwoBlockDominantGammaDuality

/-! # The right translation in the dual equal-rank integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg
open RankinSelberg.DominantRankTransport

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "U" => upperUnipotent (n + 1) F.Carrier
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier n
local notation "Row" => Fin (n + 1) → F.Carrier
local notation "Q" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1) F.Carrier)
local notation "w₀" => weylLong (n + 1) F.Carrier
local notation "θ" => quotientReflection (n + 1) F.Carrier
local notation "abv" => normalizedAbsoluteValue T

/-- On the upper-left block, longest-Weyl reflection is smaller reflection
in the lower-right block. -/
theorem quotientReflection_rankInclusion (g : G) :
    quotientReflection (r + 1) F.Carrier (rankInclusion 1 g) =
      kirillovInclusion r (θ g) := by
  have he : rankInclusion 1 g = Bruhat.insert (Fin.last r) g := by
    apply Units.ext
    ext i k
    induction i using Fin.lastCases <;> induction k using Fin.lastCases
    · rw [Iwasawa.rankInclusion_last_last, Bruhat.insert_p_p]
    · rename_i k
      rw [Iwasawa.rankInclusion_last_castSucc]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_p_succAbove (Fin.last r) g k).symm
    · rename_i i
      rw [Iwasawa.rankInclusion_castSucc_last]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_succAbove_p (Fin.last r) g i).symm
    · rename_i i k
      rw [Iwasawa.rankInclusion_castSucc_castSucc]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_succAbove_succAbove (Fin.last r) g i k).symm
  rw [he, quotientReflection_apply, ← quotientReflection_insert]

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- Right translation of the actual first dual function by `-w₀`. -/
def equalRankTranslatedDual (W : WhittakerFunctions ψ n) :
    WhittakerFunctions (ψ.scale (-1)) n :=
  translateWhittaker (ψ.scale (-1)) n (firstDualFunction ψ n W) (-w₀)

/-- The same right translation in the inverse-character model. -/
def equalRankInverseTranslatedDual (W' : InverseWhittakerFunctions ψ n) :
    InverseWhittakerFunctions (ψ.scale (-1)) n :=
  translateInverseWhittaker (ψ.scale (-1)) (secondDualFunction ψ n W') (-w₀)

private theorem dual_translate_argument (g : G) :
    w₀ * inverseTranspose r F.Carrier (g * (-w₀)) = (-1 : G) * θ g := by
  rw [map_mul, inverseTranspose_neg, inverseTranspose_weylLong, quotientReflection_apply]
  apply Units.ext
  simp only [Units.val_mul, Units.val_neg, Units.val_one, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.one_mul, Matrix.mul_assoc]

theorem equalRankTranslatedDual_apply (W : WhittakerFunctions ψ n) (g : G) :
    (equalRankTranslatedDual F n ψ W).val g = W.val ((-1 : G) * θ g) := by
  change W.val (w₀ * inverseTranspose r F.Carrier (g * (-w₀))) = _
  rw [dual_translate_argument F n]

theorem equalRankInverseTranslatedDual_apply (W' : InverseWhittakerFunctions ψ n) (g : G) :
    (equalRankInverseTranslatedDual F n ψ W').val g = W'.val ((-1 : G) * θ g) := by
  change W'.val (w₀ * inverseTranspose r F.Carrier (g * (-w₀))) = _
  rw [dual_translate_argument F n]

theorem equalRankTranslatedDual_fixed {j : ℕ} (W : WhittakerFunctions ψ n)
    (hW : ∀ (g : G) (k : K j), W.val (g * k.val) = W.val g)
    (g : G) (k : K j) :
    (equalRankTranslatedDual F n ψ W).val (g * k.val) = (equalRankTranslatedDual F n ψ W).val g := by
  rw [equalRankTranslatedDual_apply, equalRankTranslatedDual_apply, map_mul, ← mul_assoc]
  exact hW _ ⟨θ k.val, quotientReflection_mem_principalLevel F n k.val k.property⟩

theorem equalRankInverseTranslatedDual_fixed {j : ℕ} (W' : InverseWhittakerFunctions ψ n)
    (hW' : ∀ (g : G) (k : K j), W'.val (g * k.val) = W'.val g)
    (g : G) (k : K j) :
    (equalRankInverseTranslatedDual F n ψ W').val (g * k.val) =
      (equalRankInverseTranslatedDual F n ψ W').val g := by
  rw [equalRankInverseTranslatedDual_apply, equalRankInverseTranslatedDual_apply, map_mul,
    ← mul_assoc]
  exact hW' _ ⟨θ k.val, quotientReflection_mem_principalLevel F n k.val k.property⟩

/-- The Fourier transform of the averaged corner phase is the first-row
test evaluated on the negated row. -/
theorem equalRankRowPhaseCutoff_fourier (ν : AdditiveHaarMeasure F.Carrier)
    (hν : IsRowSelfDual ψ ν r) (j : ℕ) {Φ : SchwartzBruhat Row}
    (hΦ : IsRowFourierPair ψ ν (equalRankRowPhaseCutoff F n ψ j) Φ) (y : Row) :
    Φ y = equalRankFirstRowTest F n ν j (-y) := by
  have he := funext (equalRankFirstRowTest_fourierPair F n ν ψ j)
  rw [hΦ y, he, (hν (equalRankFirstRowTest F n ν j)).2 y]

private theorem row_mul_neg_weylLong (x : Row) :
    Matrix.vecMul x (-w₀).val = fun i => -(x i.rev) := by
  funext i
  simp [Units.val_neg, Matrix.vecMul, dotProduct, weylLong_entry, eq_comm]

private theorem neg_weylLong_weight (s : ℂ) : determinantWeight abv (-w₀) s = 1 := by
  have h : (-w₀) * (-w₀) = (1 : G) := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_neg, neg_mul_neg] using
      congrArg (fun g : G => g.val) (weylLong_mul_self r F.Carrier)
  have hd : abv (-w₀).val.det * abv (-w₀).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, h, Units.val_one, Matrix.det_one, map_one]
  have hh : abv (-w₀).val.det = 1 := by
    nlinarith [(abv).nonneg (-w₀).val.det]
  rw [determinantWeight, hh, Complex.ofReal_one, Complex.one_cpow]

variable [MeasurableSpace (LeftQuotient (GeneralLinear.upperUnipotent (n + 1) F.Carrier))]
  [BorelSpace (LeftQuotient (GeneralLinear.upperUnipotent (n + 1) F.Carrier))]

set_option maxHeartbeats 2600000 in
/-- The translated dual integral uses the normalized last-row test and the
same quotient measure. -/
theorem equalRankDualRow_translate (ν : AdditiveHaarMeasure F.Carrier)
    (μ : Measure Q) (hμ : ∀ g : G, MeasurePreserving (rightTranslate U g) μ μ)
    (W : WhittakerFunctions ψ n) (W' : InverseWhittakerFunctions ψ n)
    (j : ℕ) (Φ : SchwartzBruhat Row)
    (hΦ : ∀ y, Φ y = equalRankFirstRowTest F n ν j (-y)) (s : ℂ) :
    (EqualRankConverges (ψ.scale (-1)) abv μ (firstDualFunction ψ n W)
        (secondDualFunction ψ n W') Φ s ↔
      EqualRankConverges (ψ.scale (-1)) abv μ (equalRankTranslatedDual F n ψ W)
        (equalRankInverseTranslatedDual F n ψ W') (equalRankNormalizedLastRowTest F ν n j) s) ∧
    equalRankIntegral (ψ.scale (-1)) abv μ (firstDualFunction ψ n W)
        (secondDualFunction ψ n W') Φ s =
      equalRankIntegral (ψ.scale (-1)) abv μ (equalRankTranslatedDual F n ψ W)
        (equalRankInverseTranslatedDual F n ψ W') (equalRankNormalizedLastRowTest F ν n j) s := by
  let Φ' := equalRankNormalizedLastRowTest F ν n j
  have hΦ' (x : Row) : Φ' x = Φ (Matrix.vecMul x (-w₀).val) := by
    have hx : -(fun i : Fin r => -(x i.rev)) = fun i => x i.rev := by
      funext i
      exact neg_neg (x i.rev)
    rw [hΦ, row_mul_neg_weylLong, hx, ← equalRankFirstRowTest_reverse_eq]
  have h := equalRankConverges_translate_iff (ψ.scale (-1)) abv μ hμ (-w₀)
    (W := firstDualFunction ψ n W) (W' := secondDualFunction ψ n W')
    (Wg := equalRankTranslatedDual F n ψ W) (W'g := equalRankInverseTranslatedDual F n ψ W')
    (fun _ => rfl) (fun _ => rfl) hΦ' s
  have hI := equalRankIntegral_translate (ψ.scale (-1)) abv μ hμ (-w₀)
    (W := firstDualFunction ψ n W) (W' := secondDualFunction ψ n W')
    (Wg := equalRankTranslatedDual F n ψ W) (W'g := equalRankInverseTranslatedDual F n ψ W')
    (fun _ => rfl) (fun _ => rfl) hΦ' s
  rw [neg_weylLong_weight F n, one_mul] at hI
  exact ⟨h.symm, hI.symm⟩

end Langlands.Shahidi
