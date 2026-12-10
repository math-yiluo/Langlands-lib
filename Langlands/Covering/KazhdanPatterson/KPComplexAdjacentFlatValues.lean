import Langlands.Covering.KazhdanPatterson.KPComplexAdjacentFlatInverse
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleNormalization
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexLeviCharacterModels

/-! # Complex simple continuation in the singleton character model -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean BlockShape
open ComplexExponentDeformation (shiftCharacter)
open ComplexPermutation (complexPositionCharacter_eq_get complexPositionCharacter_of_length_le)

/-- The determinant-character blocks of a complex singleton induction. -/
def kpComplexCharacterBlocks {r : ℕ} (d : Fin r → ComplexCharacterData) : Blocks ℂ (singletons r) :=
  fun u => GLOneBlock.complexCharacterBlock (d u)

theorem kpComplexCharacterBlocks_isIrreducibleAdmissible {r : ℕ}
    (d : Fin r → ComplexCharacterData) (u : Fin r) :
    (kpComplexCharacterBlocks d u).IsIrreducibleAdmissible :=
  GLOneBlock.isIrreducibleAdmissible_complexCharacterBlock (d u)

theorem kpComplexCharacterBlocks_isBlockParameters {r : ℕ} (d : Fin r → ComplexCharacterData) :
    IsBlockParameters complexParameterSystem (kpComplexCharacterBlocks d) (fun u => [d u]) :=
  fun u => GLOneBlock.isComplexLanglandsParameter_complexCharacterBlock (d u)

private theorem complexPositionCharacter_eq_kpComplexCharacterFamily {r : ℕ}
    (d : Fin r → ComplexCharacterData) (s : Fin r → ℂ) :
    complexPositionCharacter (complexSingletonStandardParameters d s) =
      kpComplexCharacterFamily (fun u => (d u).weight) (fun u => s u + (d u).exponent) := by
  funext u z
  by_cases hu : u < r
  · have hlist : u < (complexSingletonStandardParameters d s).length := by
      simpa [complexSingletonStandardParameters] using hu
    rw [complexPositionCharacter_eq_get _ u hlist]
    let a : Fin r := ⟨u, hu⟩
    simp only [complexSingletonStandardParameters, List.get_ofFn]
    change (↑((shiftCharacter (d a) (s a)).character z) : ℂ) =
      kpComplexCharacterFamily (fun u => (d u).weight) (fun u => s u + (d u).exponent) a z
    rw [SimpleFiber.kpComplexCharacterFamily_apply, (shiftCharacter (d a) (s a)).character_eq]
    change
      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (d a).weight *
        (‖(z : ℂ)‖ : ℂ) ^ (2 * ((d a).exponent + s a)) =
      kpComplexCharacter (d a).weight (s a + (d a).exponent) z
    rw [kpComplexCharacter, add_comm (d a).exponent (s a),
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.cpow_mul_ofReal_nonneg (norm_nonneg (z : ℂ)), Real.rpow_two]
  · have hlist : (complexSingletonStandardParameters d s).length ≤ u := by
      simpa [complexSingletonStandardParameters] using le_of_not_gt hu
    rw [complexPositionCharacter_of_length_le _ u hlist]
    simp [kpComplexCharacterFamily, hu]

set_option backward.isDefEq.respectTransparency false in
/-- The compact-finite singleton induction is the compact-finite part of the
complex scalar principal series with the same weights and twisted exponents. -/
theorem inducedKFinite_kpComplexCharacterBlocks {r : ℕ}
    (d : Fin r → ComplexCharacterData) (s : Fin r → ℂ) :
    inducedKFinite (kpComplexCharacterBlocks d) s =
      kFiniteFunctions (principalSeries ℂ r
        (kpComplexCharacterFamily (fun u => (d u).weight) (fun u => s u + (d u).exponent)))
        (unitaryCompact ℂ r) := by
  have hχ (u : Fin r) (v : (kpComplexCharacterBlocks d u).KFinite)
      (g : GeneralLinear 1 ℂ) : v.val g = (complexSingletonChar d u g : ℂ) * v.val 1 :=
    GLOneBlock.characterBlock_apply (GLOneBlock.isSmoothCharacter_complexCharacterData (d u)) v g
  have hmem (u : Fin r) : (fun g => (complexSingletonChar d u g : ℂ)) ∈
      (kpComplexCharacterBlocks d u).space :=
    Submodule.subset_span rfl
  rw [inducedKFinite_complexSingletons_eq_standard d hχ hmem]
  change kFiniteFunctions (principalSeries ℂ r
    (complexPositionCharacter (complexSingletonStandardParameters d s))) (unitaryCompact ℂ r) = _
  rw [complexPositionCharacter_eq_kpComplexCharacterFamily]

/-- The simple Gamma-normalized continuation exists for every compact-finite
input in the singleton model. -/
def KPComplexAdjacentFlatValuesStatement : Prop :=
  ∀ (n m : ℕ), 0 < n →
  ∀ {i j : Fin (m + 1)}, j.val = i.val + 1 →
  ∀ (d : Fin (m + 1) → ComplexCharacterData)
    (f₀ : inducedKFinite (kpComplexCharacterBlocks d) 0),
    ∃ H, IsKPComplexAdjacentFlatValue n i j d f₀ H

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem kpComplexAdjacentFlatValues : KPComplexAdjacentFlatValuesStatement := by
  intro n m hn i j hij d f₀
  let V := Fin (m + 1) → ℂ
  let π := kpComplexCharacterBlocks d
  let χ := (d i).mul (d j).inverse
  let k := fun u => (d u).weight
  let e : V := fun u => (d u).exponent
  let z : V → ℂ := fun s => s i - s j + χ.exponent
  let f (s : V) := changeExponents (singletons (m + 1)) π 0 s f₀
  let F (u : V) := (f (u - e)).val
  have hmem (s : V) : (f s).val ∈ principalSeries ℂ (m + 1)
      (kpComplexCharacterFamily k (s + e)) := by
    exact (Submodule.mem_inf.mp
      ((inducedKFinite_kpComplexCharacterBlocks d s).le (f s).property)).1
  have hF : IsKPComplexFlatFamily k F := by
    refine ⟨fun u => ?_, fun u v x hx => ?_⟩
    · simpa only [F, sub_add_cancel] using hmem (u - e)
    · let κ : unitaryCompact ℂ (m + 1) := ⟨x, hx⟩
      change (f (u - e)).val κ.val = (f (v - e)).val κ.val
      rw [apply_eq_compactRestriction_one (f (u - e)) κ,
        apply_eq_compactRestriction_one (f (v - e)) κ]
      simp [f]
  choose H hH hval using fun g => kpComplexSimpleNormalization n hn hF hij g
  have hδ (s : V) : (s + e) i - (s + e) j = z s := by
    change s i + (d i).exponent - (s j + (d j).exponent) =
      s i - s j + ((d i).exponent + -(d j).exponent)
    ring
  have hweight : (k j - k i).natAbs = χ.weight.natAbs := by
    change ((d j).weight - (d i).weight).natAbs =
      ((d i).weight + -(d j).weight).natAbs
    rw [← neg_sub, Int.natAbs_neg, sub_eq_add_neg]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun s g => H g (s + e), hmem, fun g => ?_, ?_⟩
  · exact (hH g).comp (differentiable_id.add_const e).differentiableOn (fun s hs => by
      change -1 < (n : ℝ) * ((s + e) i - (s + e) j).re
      rw [hδ, mul_comm]
      exact (div_lt_iff₀ hnR).mp hs)
  · intro s hs g
    have hc := hval g (s + e) (hδ s ▸ hs)
    have hFapply : F (s + e) = (f s).val :=
      congrArg (fun u => (f u).val) (add_sub_cancel_right s e)
    rw [hFapply] at hc
    simpa only [complexSimpleGammaArgument, hweight, hδ] using hc

end Langlands.KazhdanPatterson
