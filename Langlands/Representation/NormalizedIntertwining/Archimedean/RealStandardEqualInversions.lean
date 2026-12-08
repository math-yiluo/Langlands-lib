import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardAdjacentBoundary
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTemperedClosedConeHolomorphy

/-! # Injectivity at equal real inversion differences -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

/-- Every regular value for an exchange of reordered blocks is injective when all real
inversion differences vanish. -/
def NormalizedValueInjectiveOnEqualInversionReorderings
    {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)
    {N : ℕ} {B : BlockShape N} (a : Fˣ) (π : Blocks F B) : Prop :=
  ∀ (ρ σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
      ∀ A, IsNormalizedValue S a (B := permutedShape B ρ) σ (permutedBlocks ρ π) s A →
        Function.Injective A.1

/-- Length-additive composition extends adjacent boundary injectivity to every regular
value for an exchange whose real inversion differences vanish. -/
theorem normalizedValue_injective_onReorderings_of_adjacent
    {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i))
    (hhol : NormalizedHolomorphicOnReorderings S a π)
    (hmul : TemperedLengthAdditiveValueComposition S)
    (hadj : ∀ (ρ : Equiv.Perm (Fin B.length)) (i j : Fin B.length), i.val + 1 = j.val →
      ∀ s : Fin B.length → ℂ, (s i - s j).re = 0 →
        HasInjectiveNormalizedValue S a (C := permutedShape B ρ) (Equiv.swap i j)
          (permutedBlocks ρ π) s) :
    NormalizedValueInjectiveOnEqualInversionReorderings S a π := by
  intro ρ σ s hs
  suffices h : ∀ k (ρ σ : Equiv.Perm (Fin B.length)),
      permutationInversionCount B.length σ = k →
      ∀ s : Fin B.length → ℂ,
        (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        ∀ A, IsNormalizedValue S a (B := permutedShape B ρ) σ (permutedBlocks ρ π) s A →
          Function.Injective A.1 from h _ ρ σ rfl s hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear ρ σ s hs
    intro ρ σ hk s hs
    by_cases hσ : σ = 1
    · subst σ
      intro A hA
      rw [normalizedValue_one (S := S) a hA]
      exact Function.injective_id
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hσ
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount B.length (σ * τ) + 1 =
        permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlen : permutationInversionCount B.length ((σ * τ) * τ) =
        permutationInversionCount B.length (σ * τ) + permutationInversionCount B.length τ := by
      rw [hprod, show permutationInversionCount B.length τ = 1 from
        permutationInversionCount_simpleReflection hij.symm]
      exact hcount.symm
    have hlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hd⟩
    obtain ⟨A, hA, hAinj⟩ := hadj ρ i j hij.symm s (hs _ hpair)
    have hdesc : permutationInversionCount B.length (σ * τ) < k := by omega
    let t := permutedParameter (B := B) τ s
    have hs' (ab) (hab : ab ∈ permutationInversions B.length (σ * τ)) :
        (t ab.1 - t ab.2).re = 0 := by
      refine hs (τ.symm ab.1, τ.symm ab.2) ?_
      rw [← hprod, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    obtain ⟨P, hP, hPt⟩ := hhol (τ * ρ) (σ * τ) t
      (fun ab hab => le_of_eq (hs' ab hab).symm)
    have hD : IsNormalizedValue S a (B := permutedShape B (τ * ρ)) (σ * τ)
        (permutedBlocks (τ * ρ) π) t (P.value t) := ⟨P, hP, hPt, rfl⟩
    have hDinj := ih _ hdesc (τ * ρ) (σ * τ) rfl t hs' (P.value t) hD
    have hwhole : ∀ E, IsNormalizedValue S a (B := permutedShape B ρ) ((σ * τ) * τ)
        (permutedBlocks ρ π) s E → Function.Injective E.1 := by
      intro E hE
      have hclosed (ab) (hab : ab ∈ permutationInversions B.length ((σ * τ) * τ)) :
          0 ≤ (s ab.1 - s ab.2).re := le_of_eq (hs ab (hprod ▸ hab)).symm
      have hcomp := hmul a N (permutedShape B ρ) (permutedBlocks ρ π)
        (fun l => hπ (ρ⁻¹ l)) τ (σ * τ) hlen s hclosed A (P.value t) E hA hD hE
      rw [hcomp]
      exact hDinj.comp hAinj
    exact hprod ▸ hwhole

/-- The normalized exchange of a list of real unitary discrete blocks has an injective
regular value when all its real inversion differences vanish. -/
theorem realStandardSingleton_hasInjectiveNormalizedValue_on_equalInversions
    (a : ℝˣ) {N : ℕ} (B : BlockShape N) (x : Fin B.length → RealBlock)
    (hx : ∀ l, (x l).rank = B.size l) (hdisc : ∀ l, IsRealUnitaryDiscreteBlock (x l))
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) :
    HasInjectiveNormalizedValue realParameterSystem a σ (realStandardSingletonBlocks B x) s := by
  let π := realStandardSingletonBlocks B x
  have hπ (l : Fin B.length) :
      (π l).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π l) := by
    change (realStandardBlock (B.size l) [x l]).IsIrreducibleAdmissible ∧
      IsTemperedBlock realParameterSystem (realStandardBlock (B.size l) [x l])
    rw [← hx l]
    refine ⟨isIrreducibleAdmissible_realStandardBlock_singleton (x l), [x l], ?_, ?_⟩
    · apply isRealLanglandsParameter_realStandardBlock_singleton
      intro d hd
      have h := hdisc l
      rw [hd] at h
      exact h.2
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact (hdisc l).1
  have hhol : NormalizedHolomorphicOnReorderings realParameterSystem a π := by
    intro ρ σ t ht
    exact realTemperedClosedConeHolomorphy a N (permutedShape B ρ) (permutedBlocks ρ π)
      (fun l => hπ (ρ⁻¹ l)) σ t ht
  obtain ⟨P, hP, hPs⟩ := hhol 1 σ s (fun ab hab => le_of_eq (hs ab hab).symm)
  have hA : IsNormalizedValue realParameterSystem a σ π s (P.value s) := ⟨P, hP, hPs, rfl⟩
  refine ⟨P.value s, hA, ?_⟩
  refine normalizedValue_injective_onReorderings_of_adjacent hπ hhol
    realTemperedLengthAdditiveValueComposition ?_ 1 σ s hs (P.value s) hA
  intro ρ i j hij t ht
  exact realStandardAdjacentBoundaryInjectivity realUnnormalizedPresentationExistence a N
    (permutedShape B ρ) (fun l => x (ρ⁻¹ l)) (fun l => hx (ρ⁻¹ l))
    (fun l => hdisc (ρ⁻¹ l)) i j hij t ht

end Langlands.NormalizedIntertwining.Archimedean
