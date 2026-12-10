import Langlands.Representation.NormalizedIntertwining.AdjacentPairStages
import Langlands.Representation.NormalizedIntertwining.PermutedDataTransport
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy
import Langlands.Representation.NormalizedIntertwining.Cocycle

/-!
# Adjacent transpositions of many blocks with surjective normalized value

The normalized operator of an adjacent transposition on many blocks, from the exchange of the
two blocks alone and of the two blocks in the other order: a presentation regular at the
point with surjective value.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section TwoBlocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "𝕋" => F.canonicalTopologicalData

/-- The two blocks in the other order. -/
def swapTwoBlocks {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (J₂ : Blocks.{uF, max uF uV} 𝕋 (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂)) :
    Blocks.{uF, max uF uV} 𝕋 (Shahidi.twoBlocks n₂ n₁ hn₂ hn₁) :=
  fun i => Fin.cases (J₂ 1) (fun x => Fin.cases (J₂ 0) (fun y => y.elim0) x) i

theorem permutedShape_twoBlocks_heq {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    HEq (permutedShape (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (Equiv.swap 0 1))
      (Shahidi.twoBlocks n₂ n₁ hn₂ hn₁) :=
  shape_heq_of_size _ _ (add_comm n₁ n₂) rfl fun i => by fin_cases i <;> rfl

theorem permutedBlocks_twoBlocks_heq {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (J₂ : Blocks.{uF, max uF uV} 𝕋 (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂)) :
    HEq (permutedBlocks (Equiv.swap 0 1) J₂) (swapTwoBlocks hn₁ hn₂ J₂) :=
  blocks_heq_of_shape_heq 𝕋 (add_comm n₁ n₂) (permutedShape_twoBlocks_heq hn₁ hn₂) rfl _ _
    fun i => by fin_cases i <;> rfl

end TwoBlocks

section AdjacentSwap

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (D : BlockShape N) (j : ℕ) (h : j + 1 < D.length)

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 4000000 in
/-- The adjacent transposition of the blocks `j`, `j + 1` has a presentation regular at `s` with
surjective value, when the exchange of the two blocks is holomorphic at their parameters in
both orders. (The proof shows that the value is bijective and returns surjectivity.) -/
theorem exists_adjacentSwap_surjective (hcoc : NormalizedCocycleStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} 𝕋 D)
    (hJ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible)
    (s : Fin D.length → ℂ)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : D.size ⟨j, by omega⟩ = n₁) (h₂ : D.size ⟨j + 1, h⟩ = n₂)
    (J₂ : Blocks.{uF, max uF uV} 𝕋 (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂))
    (hJ₀ : HEq (J₂ 0) (J ⟨j, by omega⟩)) (hJ₁ : HEq (J₂ 1) (J ⟨j + 1, h⟩))
    (s₂ : Fin 2 → ℂ) (hs₀ : s₂ 0 = s ⟨j, by omega⟩) (hs₁ : s₂ 1 = s ⟨j + 1, h⟩)
    (hpair : IsNormalizedHolomorphicAt F ψ ν (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂)
      (Equiv.swap 0 1) J₂ s₂)
    (hpair' : IsNormalizedHolomorphicAt F ψ ν
      (B := permutedShape (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (Equiv.swap 0 1))
      (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
      (permutedBlocks (Equiv.swap 0 1) J₂)
      (permutedParameter (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (Equiv.swap 0 1) s₂)) :
    ∃ Q : RationalFamily J
        (permutedBlocks (Equiv.swap (⟨j, by omega⟩ : Fin D.length) ⟨j + 1, h⟩) J) id
        (permutedParameter (Equiv.swap (⟨j, by omega⟩ : Fin D.length) ⟨j + 1, h⟩)),
      IsNormalizedPresentation F ψ ν (Equiv.swap (⟨j, by omega⟩ : Fin D.length) ⟨j + 1, h⟩) J Q ∧
        Q.IsRegularAt s ∧ Function.Surjective (Q.value s) := by
  let σ : Equiv.Perm (Fin D.length) := Equiv.swap ⟨j, by omega⟩ ⟨j + 1, h⟩
  obtain ⟨Q, hQ, hreg⟩ := adjacentSwap_isNormalizedHolomorphicAt ψ ν D j h J hJ s hn₁ hn₂ h₁ h₂
    J₂ hJ₀ hJ₁ s₂ hs₀ hs₁ hpair
  -- the exchange on the permuted datum
  have hp2 : IsNormalizedHolomorphicAt F ψ ν (B := Shahidi.twoBlocks n₂ n₁ hn₂ hn₁)
      (Equiv.swap 0 1) (swapTwoBlocks hn₁ hn₂ J₂)
      (permutedParameter (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (Equiv.swap 0 1) s₂ : Fin 2 → ℂ) :=
    isNormalizedHolomorphicAt_of_heq (ψ := ψ) (ν := ν) (add_comm n₁ n₂) (permutedShape_twoBlocks_heq hn₁ hn₂)
      HEq.rfl (permutedBlocks_twoBlocks_heq hn₁ hn₂ J₂) HEq.rfl hpair'
  have hσ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape D σ) σ (permutedBlocks σ J)
      (permutedParameter σ s) := by
    refine adjacentSwap_isNormalizedHolomorphicAt ψ ν (permutedShape D σ) j h (permutedBlocks σ J)
      (fun i => hJ _) (permutedParameter σ s) hn₂ hn₁ ?_ ?_ (swapTwoBlocks hn₁ hn₂ J₂) ?_ ?_
      (permutedParameter (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (Equiv.swap 0 1) s₂ : Fin 2 → ℂ)
      ?_ ?_ hp2
    · change D.size (σ⁻¹ ⟨j, by omega⟩) = n₂
      rw [show σ⁻¹ ⟨j, by omega⟩ = ⟨j + 1, h⟩ by simp [σ]]
      exact h₂
    · change D.size (σ⁻¹ ⟨j + 1, h⟩) = n₁
      rw [show σ⁻¹ ⟨j + 1, h⟩ = ⟨j, by omega⟩ by simp [σ]]
      exact h₁
    · change HEq (J₂ 1) (J (σ⁻¹ ⟨j, by omega⟩))
      rw [show σ⁻¹ ⟨j, by omega⟩ = ⟨j + 1, h⟩ by simp [σ]]
      exact hJ₁
    · change HEq (J₂ 0) (J (σ⁻¹ ⟨j + 1, h⟩))
      rw [show σ⁻¹ ⟨j + 1, h⟩ = ⟨j, by omega⟩ by simp [σ]]
      exact hJ₀
    · change s₂ ((Equiv.swap 0 1)⁻¹ 0) = s (σ⁻¹ ⟨j, by omega⟩)
      rw [show σ⁻¹ ⟨j, by omega⟩ = ⟨j + 1, h⟩ by simp [σ]]
      simpa using hs₁
    · change s₂ ((Equiv.swap 0 1)⁻¹ 1) = s (σ⁻¹ ⟨j + 1, h⟩)
      rw [show σ⁻¹ ⟨j + 1, h⟩ = ⟨j, by omega⟩ by simp [σ]]
      simpa using hs₀
  -- bijectivity from the holomorphy of the inverse
  have hinv : σ⁻¹ = σ := Equiv.swap_inv _ _
  have h₁' : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape D σ) σ⁻¹ (permutedBlocks σ J)
      (permutedParameter σ s) :=
    isNormalizedHolomorphicAt_of_heq (ψ := ψ) (ν := ν) (S₁ := permutedShape D σ) (S₂ := permutedShape D σ)
      (π₁ := permutedBlocks σ J) (π₂ := permutedBlocks σ J)
      (s₁ := permutedParameter σ s) (s₂ := permutedParameter σ s)
      rfl HEq.rfl (heq_of_eq hinv.symm) HEq.rfl HEq.rfl hσ
  have hshape : permutedShape (permutedShape D σ) σ⁻¹ = D := by
    rw [permutedShape_permutedShape]
    change permutedShape D (σ⁻¹ * σ) = D
    rw [inv_mul_cancel]
    rfl
  have h₂' : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (permutedShape D σ) σ⁻¹) σ
      (permutedBlocks (B := permutedShape D σ) σ⁻¹ (permutedBlocks σ J))
      (permutedParameter (B := permutedShape D σ) σ⁻¹ (permutedParameter σ s)) := by
    refine isNormalizedHolomorphicAt_of_heq (ψ := ψ) (ν := ν) rfl (heq_of_eq hshape.symm) ?_ ?_ ?_ ⟨Q, hQ, hreg⟩
    · exact perm_heq_of_length rfl _ _ fun i => rfl
    · refine blocks_heq_of_shape_heq 𝕋 rfl (heq_of_eq hshape.symm) rfl _ _ fun i => ?_
      change HEq (J i) (J (σ⁻¹ (σ⁻¹⁻¹ i)))
      have hi : σ⁻¹ (σ⁻¹⁻¹ i) = i := by
        simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]
      rw [hi]
    · refine param_heq_of_length rfl _ _ fun i => ?_
      change s i = s (σ⁻¹ (σ⁻¹⁻¹ i))
      simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hbij := normalizedValue_bijective_of_inverse_holomorphic hcoc ψ ν J hJ σ s h₁' h₂'
    (Q.value s) ⟨Q, hQ, hreg, rfl⟩
  exact ⟨Q, hQ, hreg, hbij.2⟩

/-- `exists_adjacentSwap_surjective` with the position `j` given with an explicit bound. -/
theorem exists_adjacentSwap_surjective_of_lt (hcoc : NormalizedCocycleStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} 𝕋 D)
    (hJ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible)
    (s : Fin D.length → ℂ) (hj : j < D.length)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : D.size ⟨j, hj⟩ = n₁) (h₂ : D.size ⟨j + 1, h⟩ = n₂)
    (J₂ : Blocks.{uF, max uF uV} 𝕋 (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂))
    (hJ₀ : HEq (J₂ 0) (J ⟨j, hj⟩)) (hJ₁ : HEq (J₂ 1) (J ⟨j + 1, h⟩))
    (s₂ : Fin 2 → ℂ) (hs₀ : s₂ 0 = s ⟨j, hj⟩) (hs₁ : s₂ 1 = s ⟨j + 1, h⟩)
    (hpair : IsNormalizedHolomorphicAt F ψ ν (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂)
      (Equiv.swap 0 1) J₂ s₂)
    (hpair' : IsNormalizedHolomorphicAt F ψ ν
      (B := permutedShape (Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (Equiv.swap 0 1))
      (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
      (permutedBlocks (Equiv.swap 0 1) J₂)
      (permutedParameter (B := Shahidi.twoBlocks n₁ n₂ hn₁ hn₂) (Equiv.swap 0 1) s₂)) :
    ∃ Q : RationalFamily J
        (permutedBlocks (Equiv.swap (⟨j, hj⟩ : Fin D.length) ⟨j + 1, h⟩) J) id
        (permutedParameter (Equiv.swap (⟨j, hj⟩ : Fin D.length) ⟨j + 1, h⟩)),
      IsNormalizedPresentation F ψ ν (Equiv.swap (⟨j, hj⟩ : Fin D.length) ⟨j + 1, h⟩) J Q ∧
        Q.IsRegularAt s ∧ Function.Surjective (Q.value s) :=
  exists_adjacentSwap_surjective ψ ν D j h hcoc J hJ s hn₁ hn₂ h₁ h₂ J₂ hJ₀ hJ₁ s₂ hs₀ hs₁ hpair hpair'

end AdjacentSwap

end Langlands.NormalizedIntertwining
