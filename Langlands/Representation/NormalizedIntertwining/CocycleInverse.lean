import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentFactors
import Langlands.Representation.NormalizedIntertwining.CocycleGammaComposition
import Langlands.Representation.NormalizedIntertwining.CocycleRegular

/-! # The unnormalized composition scalar and the normalized inverse -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial Set

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {N : ℕ} {B : BlockShape N}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ : Equiv.Perm (Fin B.length)}
  {P₁ M₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
  {Q M₂ : RationalFamily (permutedBlocks σ π)
    (permutedBlocks (B := permutedShape B σ) σ (permutedBlocks σ π)) id
    (permutedParameter (B := permutedShape B σ) σ)}
  {P₃ : RationalFamily π (permutedBlocks (σ * σ) π) id (permutedParameter (σ * σ))}
  {L₁ L₂ : Fin B.length → Fin B.length → ℂ[X]}
  {e₁ e₂ : Fin B.length → Fin B.length → ℂˣ × ℤ}

set_option maxHeartbeats 4000000 in
/-- For an involution, the composition scalar equal to the product of the two normalizing
factors gives the cleared inverse relation for the normalized families. The scalar equality
is used at regular parameters with nonzero normalizing numerators in a nonempty open set. -/
theorem normalizedInverse_of_unnormalizedScalar
    (hσ : σ * σ = 1)
    (hf₁ : IsInversionPairFactors F ψ ν σ π L₁ e₁)
    (hf₂ : IsInversionPairFactors F ψ ν (B := permutedShape B σ) σ (permutedBlocks σ π) L₂ e₂)
    (h₁ : ∀ s,
      (normalizingNumerator F.canonicalTopologicalData σ L₁ s * M₁.denAt s) • P₁.num s =
        (P₁.denAt s * normalizingDenominator F.canonicalTopologicalData σ L₁ e₁ s) • M₁.num s)
    (h₂ : ∀ s,
      (normalizingNumerator F.canonicalTopologicalData σ L₂ s * M₂.denAt s) • Q.num s =
        (Q.denAt s * normalizingDenominator F.canonicalTopologicalData σ L₂ e₂ s) • M₂.num s)
    (hP₃ : IsNormalizedPresentation F ψ ν (σ * σ) π P₃)
    {U : Set (Fin B.length → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hscalar : ∀ s ∈ U, let t := permutedParameter σ s
      normalizingNumerator F.canonicalTopologicalData σ L₁ s ≠ 0 →
      normalizingNumerator F.canonicalTopologicalData σ L₂ t ≠ 0 →
      M₁.IsRegularAt s → M₂.IsRegularAt t →
      (normalizingDenominator F.canonicalTopologicalData σ L₂ e₂ t *
        normalizingDenominator F.canonicalTopologicalData σ L₁ e₁ s) •
          (M₂.num t).comp (M₁.num s) =
        ((normalizingNumerator F.canonicalTopologicalData σ L₂ t * M₂.denAt t) *
          (normalizingNumerator F.canonicalTopologicalData σ L₁ s * M₁.denAt s)) •
          inducedIdentity π s hσ)
    (s : Fin B.length → ℂ) :
    P₃.denAt s • (Q.num (permutedParameter σ s)).comp (P₁.num s) =
      (P₁.denAt s * Q.denAt (permutedParameter σ s)) • P₃.num s := by
  let T := F.canonicalTopologicalData
  let S := permutedParameter σ
  let changeParameter := (Homeomorph.piCongrLeft (Y := fun _ : Fin B.length => ℂ) σ.symm).symm
  let a₁ := normalizingNumerator T σ L₁
  let a₂ := normalizingNumerator T σ L₂
  let b₁ := normalizingDenominator T σ L₁ e₁
  let b₂ := normalizingDenominator T σ L₂ e₂
  have ha₁ := isOpen_dense_normalizingNumerator T σ L₁ hf₁.ne_zero
  have ha₂ := isOpen_dense_normalizingNumerator T σ L₂ hf₂.ne_zero
  have ha₂' : IsOpen {s | a₂ (S s) ≠ 0} ∧ Dense {s | a₂ (S s) ≠ 0} :=
    ⟨ha₂.1.preimage changeParameter.continuous, ha₂.2.preimage changeParameter.isOpenMap⟩
  have hm₁ := isOpen_dense_regular M₁ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hm₂ := isOpen_dense_regular M₂ S (permutedParameterCLM σ) (fun _ => rfl)
    changeParameter.surjective
  have hd := isOpen_dense_inter (isOpen_dense_inter ha₁ ha₂') (isOpen_dense_inter hm₁ hm₂)
  refine cocycle_of_eqOn_open σ σ P₁ Q P₃ (hU.inter hd.1)
    (hd.2.inter_open_nonempty U hU hne) ?_ s
  rintro s ⟨hs, ⟨ha₁s, ha₂s⟩, hm₁s, hm₂s⟩
  have hnonzero :
      (a₂ (S s) * M₂.denAt (S s)) * (a₁ s * M₁.denAt s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha₂s hm₂s) (mul_ne_zero ha₁s hm₁s)
  have hcomm (x y : ℂ) :
      x • y • inducedIdentity π s hσ = y • x • inducedIdentity π s hσ := by
    rw [smul_smul, smul_smul, mul_comm]
  have hcomp : (Q.num (S s)).comp (P₁.num s) =
      (P₁.denAt s * Q.denAt (S s)) • inducedIdentity π s hσ := by
    refine (smul_right_inj hnonzero).1 ?_
    calc
      _ = ((Q.denAt (S s) * b₂ (S s)) * (P₁.denAt s * b₁ s)) •
          (M₂.num (S s)).comp (M₁.num s) := by
        rw [mul_comm (a₂ (S s) * M₂.denAt (S s)), mul_comm (Q.denAt (S s) * b₂ (S s))]
        simpa only [Representation.IntertwiningMap.smul_comp,
          Representation.IntertwiningMap.comp_smul, smul_smul] using
            congrArg₂ (fun A₂ A₁ => A₂.comp A₁) (h₂ (S s)) (h₁ s)
      _ = (P₁.denAt s * Q.denAt (S s)) •
          ((b₂ (S s) * b₁ s) • (M₂.num (S s)).comp (M₁.num s)) := by
        rw [smul_smul]
        congr 1
        ring
      _ = _ := by
        rw [hscalar s hs ha₁s ha₂s hm₁s hm₂s]
        exact hcomm _ _
  change P₃.denAt s • (Q.num (S s)).comp (P₁.num s) =
    (P₁.denAt s * Q.denAt (S s)) • P₃.num s
  rw [hcomp, normalized_num_of_eq_one ψ ν π hσ P₃ hP₃]
  exact hcomm _ _

section Adjacent

variable {i j : Fin B.length}

local notation "τ" => Equiv.swap i j
local notation "T₀" => F.canonicalTopologicalData
local notation "q" => F.canonicalTopologicalData.residueCardinality

open RankinSelberg

set_option maxHeartbeats 2000000 in
/-- At a regular parameter, the gamma product identity for two opposite adjacent
intertwiners yields the unnormalized composition scalar with denominators cleared. -/
theorem adjacent_scalar_of_gammaProduct
    (hij : i.val + 1 = j.val) (hτ : τ * τ = 1)
    (M₁ : RationalFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (M₂ : RationalFamily (permutedBlocks τ π)
      (permutedBlocks (B := permutedShape B τ) τ (permutedBlocks τ π)) id
      (permutedParameter (B := permutedShape B τ) τ))
    (s : Fin B.length → ℂ) (hreg₁ : M₁.IsRegularAt s)
    (hreg₂ : M₂.IsRegularAt (permutedParameter τ s)) {γ₁ γ₂ : ℂ}
    (hγ₁ : (L₂ i j).eval (spectralPoint q (1 - (s i - s j))) * γ₁ =
      (L₁ i j).eval (spectralPoint q (s i - s j)) *
        epsilonMonomial q (e₁ i j).1 (e₁ i j).2 (s i - s j))
    (hγ₂ : (L₁ i j).eval (spectralPoint q (1 + (s i - s j))) * γ₂ =
      (L₂ i j).eval (spectralPoint q (s j - s i)) *
        epsilonMonomial q (e₂ i j).1 (e₂ i j).2 (s j - s i))
    (hcomp : (γ₂ * γ₁) • (M₂.value (permutedParameter τ s)).comp (M₁.value s) =
      inducedIdentity π s hτ) :
    let t := permutedParameter τ s
    (normalizingDenominator T₀ τ L₂ e₂ t * normalizingDenominator T₀ τ L₁ e₁ s) •
      (M₂.num t).comp (M₁.num s) =
    ((normalizingNumerator T₀ τ L₂ t * M₂.denAt t) *
      (normalizingNumerator T₀ τ L₁ s * M₁.denAt s)) • inducedIdentity π s hτ := by
  intro t
  let a₁ := normalizingNumerator T₀ τ L₁ s
  let a₂ := normalizingNumerator T₀ τ L₂ t
  let b₁ := normalizingDenominator T₀ τ L₁ e₁ s
  let b₂ := normalizingDenominator T₀ τ L₂ e₂ t
  have hγ : (a₂ * a₁) * (γ₂ * γ₁) = b₂ * b₁ :=
    adjacent_gammaProduct (B := B) T₀ hij L₁ L₂ e₁ e₂ s hγ₁ hγ₂
  have hv₁ : M₁.num s = M₁.denAt s • M₁.value s := by
    rw [RationalFamily.value, smul_smul, mul_inv_cancel₀ hreg₁, one_smul]
  have hv₂ : M₂.num t = M₂.denAt t • M₂.value t := by
    rw [RationalFamily.value, smul_smul, mul_inv_cancel₀ hreg₂, one_smul]
  change (b₂ * b₁) • (M₂.num t).comp (M₁.num s) =
    ((a₂ * M₂.denAt t) * (a₁ * M₁.denAt s)) • inducedIdentity π s hτ
  calc
    _ = ((a₂ * a₁) * (M₂.denAt t * M₁.denAt s)) •
        ((γ₂ * γ₁) • (M₂.value t).comp (M₁.value s)) := by
      rw [← hγ, hv₁, hv₂, Representation.IntertwiningMap.smul_comp,
        Representation.IntertwiningMap.comp_smul]
      simp only [smul_smul]
      congr 1
      ring
    _ = _ := by
      rw [hcomp]
      congr 1
      ring

end Adjacent

open RankinSelberg

set_option maxHeartbeats 6000000 in
/-- The adjacent gamma composition identity gives the normalized adjacent inverse. -/
theorem normalizedAdjacentInverse_of_gammaComposition
    (hcomp : AdjacentGammaCompositionStatement.{uF, uV}) :
    NormalizedAdjacentInverseStatement.{uF, uV} := by
  intro p hp F ψ ν N B π hπ i j hij P₁ Q P₃ hn₁ hn₂ hn₃
  let T := F.canonicalTopologicalData
  let := T.topology
  let (n : ℕ) := T.generalLinearTopologicalGroup n
  let τ := Equiv.swap i j
  let q := T.residueCardinality
  obtain ⟨L₁, e₁, M₁, hf₁, hM₁, heq₁⟩ := hn₁
  obtain ⟨L₂, e₂, M₂, hf₂, hM₂, heq₂⟩ := hn₂
  have hτ : τ * τ = 1 := Equiv.swap_mul_self i j
  have hinv : τ⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
  have hi : τ⁻¹ i = j := by rw [hinv, Equiv.swap_apply_left]
  have hj : τ⁻¹ j = i := by rw [hinv, Equiv.swap_apply_right]
  have hpair : (i, j) ∈ permutationInversions B.length τ := by
    rw [permutationInversions_adjacent B hij.symm]
    exact Finset.mem_singleton_self _
  obtain ⟨hL₁, he₁⟩ := hf₁ (i, j) hpair
  have hpair₂ :
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (π (τ⁻¹ i))
        (contragredientBlock π (τ⁻¹ j)) (L₂ i j) ∧
      IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (π (τ⁻¹ i))
        (contragredientBlock π (τ⁻¹ j)) (e₂ i j) :=
    hf₂ (i, j) hpair
  rw [hi, hj] at hpair₂
  obtain ⟨hL₂, he₂⟩ := hpair₂
  obtain ⟨G₁, hG₁, hEval₁⟩ := exists_blockPairGammaFactor_of_factors F ψ ν
    (π i) (π j) (hπ j).2 hL₁ hL₂ he₁
  obtain ⟨G₂, hG₂, hEval₂⟩ := exists_blockPairGammaFactor_of_factors F ψ ν
    (π j) (π i) (hπ i).2 hL₂ hL₁ he₂
  obtain ⟨U, hU, hne, hUcomp⟩ := hcomp p F ψ ν N B π hπ i j hij.symm M₁ M₂ hM₁ hM₂
    G₁ G₂ hG₁ hG₂
  refine normalizedInverse_of_unnormalizedScalar hτ hf₁ hf₂ heq₁ heq₂ hn₃ hU hne ?_
  intro s hs t ha₁ ha₂ hm₁ hm₂
  have hPd₁ : (L₂ i j).eval (spectralPoint q (1 - (s i - s j))) ≠ 0 := by
    simp only [normalizingNumerator, permutationInversions_adjacent B hij.symm,
      Finset.prod_singleton] at ha₂
    change (L₂ i j).eval (spectralPoint q (1 + s (τ⁻¹ i) - s (τ⁻¹ j))) ≠ 0 at ha₂
    rw [hi, hj] at ha₂
    rw [show 1 - (s i - s j) = 1 + s j - s i by ring]
    exact ha₂
  have hPd₂ : (L₁ i j).eval (spectralPoint q (1 - (s j - s i))) ≠ 0 := by
    simpa only [normalizingNumerator, permutationInversions_adjacent B hij.symm,
      Finset.prod_singleton, show 1 - (s j - s i) = 1 + s i - s j by ring] using ha₁
  have hγ₂ := hEval₂ (s j - s i) hPd₂
  rw [show 1 - (s j - s i) = 1 + (s i - s j) by ring] at hγ₂
  exact adjacent_scalar_of_gammaProduct hij.symm hτ M₁ M₂ s hm₁ hm₂
    (hEval₁ (s i - s j) hPd₁) hγ₂ (hUcomp s hs hm₁ hm₂)

end Langlands.NormalizedIntertwining
