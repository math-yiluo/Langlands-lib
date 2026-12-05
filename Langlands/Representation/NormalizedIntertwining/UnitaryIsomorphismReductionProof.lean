import Langlands.Representation.NormalizedIntertwining.HolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-!
# Reduction of the unitary isomorphism statement

Holomorphy follows from the adjacent case, and the cocycle for a permutation
and its inverse gives bijectivity of their regular values.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

private theorem inversionDifference_zero_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → ℂ)
    (hs : ∀ ij ∈ permutationInversions m σ, (s ij.1 - s ij.2).re = 0) :
    ∀ ij ∈ permutationInversions m σ⁻¹, (s (σ⁻¹ ij.1) - s (σ⁻¹ ij.2)).re = 0 := by
  intro ij hij
  obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff m _ _).1 hij
  have h : (σ⁻¹ ij.2, σ⁻¹ ij.1) ∈ permutationInversions m σ := by
    apply (mem_permutationInversions_iff m _ _).2
    refine ⟨hinv, ?_⟩
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hlt
  have he := hs _ h
  simp only [Complex.sub_re] at he ⊢
  linarith

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}

private theorem unitary_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (hadj : AdjacentUnitaryHolomorphyStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  refine normalized_holomorphic_of_adjacent hcoc hunn hpair
    (fun {_} ρ => letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.representation)
    (· = 0) ?_ π hπ σ s hs
  intro n C ρ hρ i j hij t ht
  exact hadj p F ψ ν n C ρ hρ i j hij t ht

set_option maxHeartbeats 1000000 in
/-- The composition of regular values for two permutations with product one
is bijective. -/
theorem bijective_comp_of_product_eq_one
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ σ' : Equiv.Perm (Fin B.length)} (hone : σ' * σ = 1)
    {P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    (hP : IsNormalizedPresentation F ψ ν σ π P)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter σ s)) :
    Function.Bijective (fun f => Q.value (permutedParameter σ s) (P.value s f)) := by
  obtain ⟨R, hR, hRs⟩ := exists_identity_presentation (ψ := ψ) (ν := ν) hunn hπ (σ' * σ) hone
  have h := hRs s
  have hc := value_eq_comp_of_normalized hcoc hπ hP hQ hR hPs hQs h.1
  have hb : Function.Bijective ((Q.value (permutedParameter σ s)).comp (P.value s)) :=
    hc ▸ h.2
  exact hb

set_option maxHeartbeats 1500000 in
/-- The adjacent unitary case and the normalized cocycle imply the unitary
isomorphism statement. -/
theorem unitaryIsomorphismReduction : UnitaryIsomorphismReductionStatement.{uF, uV} := by
  intro hcoc hunn hpair hadj p _ F ψ ν N B π hπ σ s hs
  let hHol {N' : ℕ} {B' : BlockShape N'} {π' : Blocks F.canonicalTopologicalData B'} :=
    unitary_holomorphic (ψ := ψ) (ν := ν) (π := π') hcoc hunn hpair hadj
  refine ⟨hHol hπ σ s hs, ?_⟩
  intro A hA
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  have hirr (i : Fin B.length) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
    ⟨(hπ i).1, (hπ i).2.1⟩
  let π' := permutedBlocks σ π
  let s' := permutedParameter σ s
  have hπ' (i : Fin B.length) := hπ (σ⁻¹ i)
  have hs' := inversionDifference_zero_inv σ s hs
  obtain ⟨Q, hQ, hQs⟩ := hHol (π' := π') hπ' σ⁻¹ s' hs'
  have hcomp := bijective_comp_of_product_eq_one hcoc hunn hirr
    (inv_mul_cancel σ) hP hQ hPs hQs
  let π'' := permutedBlocks (B := permutedShape B σ) σ⁻¹ π'
  let s'' := permutedParameter (B := permutedShape B σ) σ⁻¹ s'
  have hπ'' (i : Fin B.length) := hπ' ((σ⁻¹)⁻¹ i)
  have hs'' := inversionDifference_zero_inv σ⁻¹ s' hs'
  obtain ⟨R, hR, hRs⟩ := hHol (π' := π'') hπ'' (σ⁻¹)⁻¹ s'' hs''
  have hirr' (i : Fin (permutedShape B σ).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π' i).representation ∧ (π' i).IsAdmissible :=
    ⟨(hπ' i).1, (hπ' i).2.1⟩
  have hcomp' := bijective_comp_of_product_eq_one hcoc hunn hirr'
    (inv_mul_cancel σ⁻¹) hQ hR hQs hRs
  have hinjQ : Function.Injective (Q.value s') :=
    fun x y hxy => hcomp'.1 (congrArg (R.value s'') hxy)
  refine ⟨fun x y hxy => hcomp.1 (congrArg (Q.value s') hxy), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := hcomp.2 (Q.value s' x)
  exact ⟨y, hinjQ hy⟩

end Langlands.NormalizedIntertwining
