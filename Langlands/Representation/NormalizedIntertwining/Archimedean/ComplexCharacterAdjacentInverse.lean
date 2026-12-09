import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceProof

/-!
# Inversion of adjacent normalized swaps on complex singleton character blocks

For every tuple of irreducible admissible blocks of `GL_1(ℂ)` (arbitrary continuous
characters, not only unitary ones), two successive normalized adjacent swaps compose
meromorphically to the identity. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.Analysis.SeveralComplex BlockShape

open private complex_singleton_eq_of_compact openDense_inter openDense_nonzero
  permutedParameter_differentiable_surjective normalizedValue_identity_apply
  pairSlice_normalized_value_reindex
  from Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentInverse

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

local notation "PS" => complexParameterSystem
local notation "τ" => Equiv.swap (0 : Fin 2) 1

variable {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n)

local notation "pos₂" => ComplexBlock.pos p hp
local notation "E" => ComplexBlock.block p hp
local notation "sw" => Equiv.swap (pos₂ 0) (pos₂ 1)
local notation "S₂" => pairParameter p hp

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Two successive normalized swaps of the adjacent positions `p`, `p + 1` of a tuple of
irreducible admissible blocks of `GL_1(ℂ)` compose meromorphically to the identity: the cleared
form of `N(s_p, s_p π, s_p s) N(s_p, π, s) = 1`. -/
theorem complexCharacterAdjacentInverse_singletons (a : ℂˣ) (π : Blocks ℂ (singletons n))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) :
    NormalizedCocycleAt PS a sw sw π := by
  intro P Q R hP hQ hR
  choose d hmem₀ hχ₀ using fun i => exists_complexCharacterData_of_block (π i) (hπ i)
  have hmem (i : Fin n) : (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space := hmem₀ i
  have hχ (i : Fin n) (v : (π i).KFinite) (g : Langlands.GeneralLinear ((singletons n).size i) ℂ) :
      v.val g = (complexSingletonChar d i g : ℂ) * v.val 1 := hχ₀ i v g
  let π' : Blocks ℂ (singletons n) := permutedBlocks (B := singletons n) sw π
  let ρ := pairBlocks p hp π
  let ρ' : Blocks ℂ (singletons 2) := permutedBlocks (B := singletons 2) τ ρ
  have hπ' (i : Fin n) : (π' i).IsIrreducibleAdmissible := hπ (sw⁻¹ i)
  have hρ (i : Fin 2) : (ρ i).IsIrreducibleAdmissible := hπ (pos₂ i)
  have hρ' (i : Fin 2) : (ρ' i).IsIrreducibleAdmissible := hρ (τ⁻¹ i)
  obtain ⟨P₂, hP₂⟩ := exists_complexNormalizedPresentation (B := singletons 2)
    unnormalizedPresentationExistence.2 a hρ τ
  obtain ⟨Q₂, hQ₂⟩ := exists_complexNormalizedPresentation (B := singletons 2)
    unnormalizedPresentationExistence.2 a hρ' τ
  obtain ⟨R₂, hR₂⟩ :=
    exists_complexNormalizedPresentation (B := singletons 2) unnormalizedPresentationExistence.2 a
      hρ (τ * τ)
  have hcomp₂ := complexRankOneInverse a ρ hρ P₂ Q₂ R₂ hP₂ hQ₂ hR₂
  let θ : (Fin n → ℂ) → Fin n → ℂ := permutedParameter (B := singletons n) sw
  let η : (Fin 2 → ℂ) → Fin 2 → ℂ := permutedParameter (B := singletons 2) τ
  have hθ := permutedParameter_differentiable_surjective sw
  have hη := permutedParameter_differentiable_surjective τ
  have hSd := pairParameter_differentiable p hp
  have hSs := pairParameter_surjective p hp
  have hAmbient := openDense_inter
    (openDense_inter
      (openDense_nonzero differentiable_id Function.surjective_id P.den_differentiable P.den_ne_zero)
      (openDense_nonzero hθ.1 hθ.2 Q.den_differentiable Q.den_ne_zero))
    (openDense_nonzero differentiable_id Function.surjective_id R.den_differentiable R.den_ne_zero)
  have hPair := openDense_inter
    (openDense_inter
      (openDense_nonzero hSd hSs P₂.den_differentiable P₂.den_ne_zero)
      (openDense_nonzero (hη.1.comp hSd) (hη.2.comp hSs) Q₂.den_differentiable Q₂.den_ne_zero))
    (openDense_nonzero hSd hSs R₂.den_differentiable R₂.den_ne_zero)
  have hOpen := openDense_inter hAmbient hPair
  obtain ⟨t₀, ht₀⟩ := hOpen.2.nonempty
  let hadm := fun i => (hπ' i).2
  let T := P.compPermuted Q hadm ht₀.1.1.1 ht₀.1.1.2
  have heq : ∀ t, R.den t • T.num t = T.den t • R.num t := by
    refine T.weighted_num_eq_of_nonempty_open R R.den_differentiable T.den_differentiable
      hOpen.1 ⟨t₀, ht₀⟩ ?_
    rintro t ⟨⟨⟨hPt, hQt⟩, hRt⟩, ⟨⟨hPt₂, hQt₂⟩, hRt₂⟩⟩
    have hval₂ : (Q₂.value (η (S₂ t))).val.comp (P₂.value (S₂ t)).val =
        (R₂.value (S₂ t)).val := by
      change ((Q₂.den (η (S₂ t)))⁻¹ • (Q₂.num (η (S₂ t))).val).comp
        ((P₂.den (S₂ t))⁻¹ • (P₂.num (S₂ t)).val) =
        (R₂.den (S₂ t))⁻¹ • (R₂.num (S₂ t)).val
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      exact smul_eq_of_cocycle hRt₂ hPt₂ hQt₂ (hcomp₂ (S₂ t))
    have hinv : sw * sw = 1 := by simp
    have hinv₂ : τ * τ = 1 := by simp
    have hval : T.value t = R.value t := by
      apply Subtype.ext
      apply LinearMap.ext
      intro f
      apply complex_singleton_eq_of_compact (π := permutedBlocks (B := singletons n) (sw * sw) π)
        (fun i => d ((sw * sw).symm i)) (fun i => hχ ((sw * sw).symm i))
        (fun i => hmem ((sw * sw).symm i))
      intro k
      let f₂ := pairSlice p hp (π := π) d hχ hmem t k f
      let v₂ := (P₂.value (S₂ t)).val f₂
      have hslice (u : unitaryCompact ℂ 2) :
          ((P.value t).val f).val (E u.val * k.val) = v₂.val u.val :=
        pairSlice_normalized_value p hp d hχ hmem P P₂ a hπ
          hP hP₂ t hPt hPt₂ f k u
      have hreverse := pairSlice_normalized_value_reindex p hp (π := π')
        (fun i => d ((sw).symm i)) (fun i => hχ ((sw).symm i)) (fun i => hmem ((sw).symm i)) hπ' a Q
        (pairBlocks_permuted p hp π) Q₂ hQ hQ₂ (pairParameter_permuted p hp t)
        hQt hQt₂ ((P.value t).val f) k v₂ hslice 1
      calc
        _ = ((Q.value (θ t)).val ((P.value t).val f)).val k.val := by
          rw [P.compPermuted_value Q hadm ht₀.1.1.1 ht₀.1.1.2 t]
          rfl
        _ = ((Q₂.value (η (S₂ t))).val v₂).val 1 := by
          simpa only [θ, η, OneMemClass.coe_one, map_one, one_mul] using hreverse
        _ = ((R₂.value (S₂ t)).val f₂).val 1 :=
          congrArg (fun A => (A f₂).val (1 : Langlands.GeneralLinear 2 ℂ)) hval₂
        _ = f.val k.val := by
          rw [normalizedValue_identity_apply hinv₂ a R₂ hR₂ hRt₂ f₂]
          calc
            _ = f.val (E 1 * k.val) := pairSlice_apply p hp (π := π) d hχ hmem t k f 1
            _ = f.val k.val := by rw [map_one, one_mul]
        _ = _ := (congrFun (normalizedValue_identity_apply hinv a R hR hRt f) k.val).symm
    have hTt : T.IsRegularAt t := mul_ne_zero hPt hQt
    have hTnum : T.den t • T.value t = T.num t := smul_inv_smul₀ hTt _
    have hRnum : R.den t • R.value t = R.num t := smul_inv_smul₀ hRt _
    rw [← hTnum, ← hRnum, hval, smul_smul, smul_smul, mul_comm]
  exact fun t => congrArg Subtype.val (heq t)


end Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent
