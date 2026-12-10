import Langlands.Representation.NormalizedIntertwining.BlockDiagonalValue
import Langlands.Representation.NormalizedIntertwining.CocycleReduction
import Langlands.Representation.NormalizedIntertwining.NormalizedComposition

/-!
# Scaling rational presentations in stages

The denominator of a presentation in stages is the product of the inner
denominators. The corresponding numerator is multilinear in the inner
numerators. These formulas lift a cleared scaling relation on each stage to a
cleared relation on the flattened family. Composition with a fixed first family
preserves the cleared relation for the second family.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Stages

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- Scaling each of the inner presentations multiplies the family in stages by the
product of the scalars, expressed as an identity of cleared numerators. -/
def ScaledStagesRelationStatement : Prop :=
  ∀ (T : F.TopologicalData) {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))
    (P Q : ∀ g,
      RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (c : ∀ g, (Fin (S g).length → ℂ) → ℂ),
    (∀ g s, (P g).denAt s • (Q g).num s = ((Q g).denAt s * c g s) • (P g).num s) →
    ∀ t, (stagesFamily T B S δ σ P).denAt t • (stagesFamily T B S δ σ Q).num t =
      ((stagesFamily T B S δ σ Q).denAt t * ∏ g, c g (unflatParameter B S t g)) •
        (stagesFamily T B S δ σ P).num t

set_option maxHeartbeats 1000000 in
theorem scaledStagesRelation : ScaledStagesRelationStatement (F := F) := by
  intro T N B S δ σ P Q c h t
  simp only [stagesFamily_denAt]
  change (∏ g, (P g).denAt (unflatParameter B S t g)) • stagesNumerator T B S δ σ Q t =
    ((∏ g, (Q g).denAt (unflatParameter B S t g)) * ∏ g, c g (unflatParameter B S t g)) •
      stagesNumerator T B S δ σ P t
  simp only [stagesNumerator_eq_stagesOperator]
  rw [← Finset.prod_mul_distrib, ← stagesOperator_smul, ← stagesOperator_smul]
  exact congrArg (stagesOperator T B S δ σ t) (funext fun g => h g _)

end Stages

section Composition

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {σ τ : Equiv.Perm (Fin B.length)}
  (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
  (P₂ Q₂ : RationalFamily (permutedBlocks σ π)
    (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
    (permutedParameter (B := permutedShape B σ) τ))

/-- The denominator of a composite is nonzero on the joint regular locus. -/
theorem exists_compose_denAt_ne_zero :
    ∃ t, P₁.denAt t * P₂.denAt (permutedParameter σ t) ≠ 0 := by
  have h₁ := isOpen_dense_regular P₁ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have h₂ := isOpen_dense_regular P₂ (permutedParameter σ) (permutedParameterCLM σ)
    (fun _ => rfl) (permutedParameter_surjective σ)
  obtain ⟨t, ht₁, ht₂⟩ := (isOpen_dense_inter h₁ h₂).2.nonempty
  exact ⟨t, mul_ne_zero ht₁ ht₂⟩

set_option maxHeartbeats 2000000 in
/-- A cleared scaling relation on the second presentation pulls back along the first
permutation and holds for the composite presentations. -/
theorem scaledComposeRelation
    (hP : ∃ t, P₁.denAt t * P₂.denAt (permutedParameter σ t) ≠ 0)
    (hQ : ∃ t, P₁.denAt t * Q₂.denAt (permutedParameter σ t) ≠ 0)
    (c : (Fin (permutedShape B σ).length → ℂ) → ℂ)
    (h : ∀ s, P₂.denAt s • Q₂.num s = (Q₂.denAt s * c s) • P₂.num s)
    (t : Fin B.length → ℂ) :
    (P₁.compose P₂ hP).denAt t • (P₁.compose Q₂ hQ).num t =
      ((P₁.compose Q₂ hQ).denAt t * c (permutedParameter σ t)) • (P₁.compose P₂ hP).num t := by
  let s := permutedParameter σ t
  have h' := congrArg (fun A => A.comp (P₁.num t)) (h s)
  have hs (a : ℂ) (A : InducedMap T (permutedShape B σ) (permutedBlocks σ π) s
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ s)) :
      (a • A).comp (P₁.num t) = a • A.comp (P₁.num t) := by
    simpa only [one_smul, mul_one] using intertwiningMap_smul_comp_smul a 1 A (P₁.num t)
  simp only [hs] at h'
  simp only [RationalFamily.compose_denAt, RationalFamily.compose_num]
  change (P₁.denAt t * P₂.denAt s) • (Q₂.num s).comp (P₁.num t) =
    ((P₁.denAt t * Q₂.denAt s) * c s) • (P₂.num s).comp (P₁.num t)
  rw [mul_assoc, mul_smul, mul_smul, h']

end Composition

section Normalization

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ τ : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 4000000 in
/-- The actual composite presentation is normalized when the permutations are length
additive. The convergent integral cocycle provides the needed cleared relation. -/
theorem isNormalizedPresentation_compose_of_length_additive
    (hintegral : IntegralCocycleStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {P₂ : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    (h₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (h₂ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) τ (permutedBlocks σ π) P₂)
    (h : ∃ t, P₁.denAt t * P₂.denAt (permutedParameter σ t) ≠ 0) :
    IsNormalizedPresentation F ψ ν (τ * σ) π (P₁.compose P₂ h) := by
  obtain ⟨L, e, hL⟩ := hpair p F ψ ν N B π hπ (τ * σ)
  obtain ⟨M, hM⟩ := hunn p F ψ ν N B π hπ (τ * σ)
  have hb := exists_normalizingNumerator_mul_denAt_ne_zero hL hM
  have hR := isNormalizedPresentation_normalizedScale hL hM hb
  refine ⟨L, e, M, hL, hM, fun t => ?_⟩
  have hc := cocycleAt_of_length_additive (ν := ν) hintegral hπ hlen
    P₁ P₂ (normalizedScale L e M hb) h₁ h₂ hR t
  rw [RationalFamily.compose_denAt, RationalFamily.compose_num]
  exact smul_relation_of_cocycle hc (normalizedScale_denAt L e M hb t)
    (normalizedScale_num L e M hb t)

end Normalization

end Langlands.NormalizedIntertwining
