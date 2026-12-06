import Langlands.Representation.NormalizedIntertwining.CocycleInputs
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Group.GL.InversionRoots
import Langlands.Representation.Classification.SegmentFullJacquetCentral

/-!
# Reduction of the normalized intertwining cocycle relation

The composition of convergent integrals yields the normalized relation for
length-additive products. Analytic continuation gives the cleared equality
at every parameter. Associativity and induction on permutation length
extend it using the inverse relation for adjacent transpositions.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Set Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N}

private def permutedParameterHomeomorph (σ : Equiv.Perm (Fin B.length)) :
    (Fin B.length → ℂ) ≃ₜ (Fin (permutedShape B σ).length → ℂ) where
  toFun := permutedParameter σ
  invFun := fun s i => s (σ i)
  left_inv s := funext fun i => congrArg s (σ.symm_apply_apply i)
  right_inv s := funext fun i => congrArg s (σ.apply_symm_apply i)
  continuous_toFun := (permutedParameterCLM σ).continuous
  continuous_invFun := Pi.continuous_precomp' σ

theorem permutedParameter_surjective (σ : Equiv.Perm (Fin B.length)) :
    Function.Surjective (permutedParameter σ) :=
  (permutedParameterHomeomorph σ).surjective

private theorem normalized_value_of_cleared {T : F.TopologicalData} {B' : BlockShape N}
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
    {θ : (Fin B.length → ℂ) → Fin B'.length → ℂ}
    {P M : RationalFamily π π' id θ} {s : Fin B.length → ℂ} {a b : ℂ}
    (hP : P.IsRegularAt s) (hM : M.IsRegularAt s) (ha : a ≠ 0)
    (h : (a * M.denAt s) • P.num s = (P.denAt s * b) • M.num s) :
    P.value s = (b / a) • M.value s := by
  have hP' : P.denAt s ≠ 0 := hP
  have hM' : M.denAt s ≠ 0 := hM
  have hn : P.num s = (a * M.denAt s)⁻¹ • ((P.denAt s * b) • M.num s) := by
    rw [← h, smul_smul, inv_mul_cancel₀ (mul_ne_zero ha hM'), one_smul]
  rw [RationalFamily.value, hn, RationalFamily.value, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The cleared normalized composition relation for a fixed pair of permutations and fixed
blocks. The target of the product presentation is expressed using the successive permutations. -/
def CocycleAt (σ τ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) : Prop :=
  ∀ (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (R : RationalFamily π (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (fun s => permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s))),
    IsNormalizedPresentation F ψ ν σ π P →
    IsNormalizedPresentation F ψ ν (B := permutedShape B σ) τ (permutedBlocks σ π) Q →
    IsNormalizedPresentation F ψ ν (τ * σ) π R →
    ∀ s, R.denAt s • (Q.num (permutedParameter σ s)).comp (P.num s) =
      (P.denAt s * Q.denAt (permutedParameter σ s)) • R.num s

set_option maxHeartbeats 4000000 in
/-- The normalized relation for length-additive products, given the corresponding identity
of convergent integrals. -/
theorem cocycleAt_of_length_additive
    (hintegral : IntegralCocycleStatement.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    CocycleAt (ν := ν) σ τ π := by
  intro P Q R hP hQ hR s
  obtain ⟨L₁, e₁, M₁, hf₁, hM₁, heq₁⟩ := hP
  obtain ⟨L₂, e₂, M₂, hf₂, hM₂, heq₂⟩ := hQ
  obtain ⟨L₃, e₃, M₃, hf₃, hM₃, heq₃⟩ := hR
  obtain ⟨c₁, hM₁⟩ := hM₁
  obtain ⟨c₂, hM₂⟩ := hM₂
  obtain ⟨c₃, hM₃⟩ := hM₃
  let c := max c₁ (max c₂ c₃)
  let T := F.canonicalTopologicalData
  let S := permutedParameter σ
  let hT := permutedParameterHomeomorph σ
  have hreg₁ := isOpen_dense_regular P id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hreg₂ := isOpen_dense_regular Q S (permutedParameterCLM σ) (fun _ => rfl) hT.surjective
  have hreg₃ := isOpen_dense_regular R id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have ha₁ := isOpen_dense_normalizingNumerator T σ L₁ hf₁.ne_zero
  have ha₂ := isOpen_dense_normalizingNumerator T τ L₂ hf₂.ne_zero
  have ha₂' : IsOpen {t | normalizingNumerator T τ L₂ (S t) ≠ 0} ∧
      Dense {t | normalizingNumerator T τ L₂ (S t) ≠ 0} :=
    ⟨ha₂.1.preimage hT.continuous, ha₂.2.preimage hT.isOpenMap⟩
  have hd := isOpen_dense_inter (isOpen_dense_inter hreg₁ hreg₂)
    (isOpen_dense_inter hreg₃ (isOpen_dense_inter ha₁ ha₂'))
  have hopen := isOpen_convergenceRegion B.length c
  have hn := hd.2.inter_open_nonempty _ hopen (convergenceRegion_nonempty B.length c)
  refine comp_eq_of_eqOn_open S (permutedParameterCLM σ) (fun _ => rfl)
    P Q R (hopen.inter hd.1) hn ?_ s
  rintro t ⟨ht : t ∈ convergenceRegion B.length c, ⟨⟨htP, htQ⟩, htR, hta₁, hta₂⟩⟩
  have ht₁ := hM₁ t fun ij hij =>
    (le_max_left c₁ (max c₂ c₃)).trans_lt
      (ht ij.1 ij.2 ((mem_permutationInversions_iff _ _ _).1 hij).1)
  have ht₃ := hM₃ t fun ij hij =>
    ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃))).trans_lt
      (ht ij.1 ij.2 ((mem_permutationInversions_iff _ _ _).1 hij).1)
  have ht₂ := hM₂ (S t) fun ij hij => by
    let ij' := permutationOnPairs σ.symm ij
    have hmem : ij' ∈ permutationInversions B.length (τ * σ) := by
      rw [(permutationInversions_mul_of_length_additive τ σ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ij, hij, rfl⟩)
    exact ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃))).trans_lt
      (ht ij'.1 ij'.2 ((mem_permutationInversions_iff _ _ _).1 hmem).1)
  have hlencard : (permutationInversions B.length (τ * σ)).card =
      (permutationInversions B.length σ).card + (permutationInversions B.length τ).card := by
    rw [add_comm]
    simpa only [permutationInversionCount_eq_card_permutationInversions] using hlen
  have hcomp := hintegral p F ψ ν N B π hπ σ τ hlencard t
    (M₁.value t) (M₂.value (S t)) (M₃.value t) ht₁.2 ht₂.2 ht₃.2
  obtain ⟨ha, hb⟩ := normalizingFactors_mul_of_length_additive hf₁ hf₂ hf₃ hlen t
  have hta₃ : normalizingNumerator T (τ * σ) L₃ t ≠ 0 := by
    rw [ha]
    exact mul_ne_zero hta₁ hta₂
  let M₃' : RationalFamily π
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (fun z => permutedParameter (B := permutedShape B σ) τ (permutedParameter σ z)) := M₃
  have hcomp' : (M₂.value (S t)).comp (M₁.value t) = M₃'.value t := hcomp
  let r₁ := normalizingDenominator T σ L₁ e₁ t / normalizingNumerator T σ L₁ t
  let r₂ := normalizingDenominator T τ L₂ e₂ (S t) / normalizingNumerator T τ L₂ (S t)
  let r₃ := normalizingDenominator T (τ * σ) L₃ e₃ t / normalizingNumerator T (τ * σ) L₃ t
  have hv₁ : P.value t = r₁ • M₁.value t :=
    normalized_value_of_cleared (s := t) htP ht₁.1 hta₁ (heq₁ t)
  have hv₂ : Q.value (S t) = r₂ • M₂.value (S t) :=
    normalized_value_of_cleared (s := S t) htQ ht₂.1 hta₂ (heq₂ (S t))
  have hv₃ : R.value t = r₃ • M₃'.value t :=
    normalized_value_of_cleared (P := R) (M := M₃') (s := t) htR ht₃.1 hta₃ (heq₃ t)
  have hr : r₂ * r₁ = r₃ := by
    dsimp only [r₁, r₂, r₃, S, T]
    rw [ha, hb]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  apply cleared_of_value_comp (L := S) (s := t) htP htQ htR
  rw [hv₁, hv₂, Representation.IntertwiningMap.smul_comp,
    Representation.IntertwiningMap.comp_smul, smul_smul, hcomp', hr, hv₃]

private theorem permutedBlocks_irreducible_admissible
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (σ : Equiv.Perm (Fin B.length)) :
    ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible ((permutedBlocks σ π) i).representation ∧
        ((permutedBlocks σ π) i).IsAdmissible :=
  fun i => hπ (σ.symm i)

private theorem normalizedPresentation_exists
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation F ψ ν σ π P := by
  obtain ⟨M, hM⟩ := hM p F ψ ν N B π hπ σ
  obtain ⟨L, e, hf⟩ := hpair p F ψ ν N B π hπ σ
  exact exists_isNormalizedPresentation_of_pairFactors hf hM

section Associativity

variable {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ τ ρ : Equiv.Perm (Fin B.length)}
  (hM : UnnormalizedPresentationExistence.{uF, uV})
  (hpair : InversionPairFactorsExistence.{uF, uV})
  (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)

include hM hpair hπ

set_option maxHeartbeats 4000000 in
/-- Reassociate a chain of three normalized compositions to obtain the composition
whose first step is the product of the first two permutations. -/
private theorem cocycleAt_assoc_right
    (hστ : CocycleAt (ν := ν) σ τ π)
    (hτρ : CocycleAt (ν := ν) (B := permutedShape B σ) τ ρ (permutedBlocks σ π))
    (hσ_ρτ : CocycleAt (ν := ν) σ (ρ * τ) π) :
    CocycleAt (ν := ν) (τ * σ) ρ π := by
  intro D C G hD hC hG s
  have hσπ := permutedBlocks_irreducible_admissible hπ σ
  obtain ⟨A, hA⟩ := normalizedPresentation_exists (ν := ν) hM hpair hπ σ
  obtain ⟨Q, hQ⟩ := normalizedPresentation_exists (ν := ν) hM hpair hσπ τ
  obtain ⟨E, hE⟩ := normalizedPresentation_exists (ν := ν) hM hpair hσπ (ρ * τ)
  let S := permutedParameter σ
  let T := permutedParameter (B := permutedShape B σ) τ
  exact chain_comp_of_right S (permutedParameterCLM σ) (fun _ => rfl)
    (permutedParameter_surjective σ) T (permutedParameterCLM τ) (fun _ => rfl)
    (permutedParameter_surjective τ) A Q C D E G
    (hστ A Q D hA hQ hD) (hτρ Q C E hQ hC hE) (hσ_ρτ A E G hA hE hG) s

set_option maxHeartbeats 4000000 in
/-- Reassociate a chain of three normalized compositions to obtain the composition
whose second step is the product of the last two permutations. -/
private theorem cocycleAt_assoc_left
    (hστ : CocycleAt (ν := ν) σ τ π)
    (hτρ : CocycleAt (ν := ν) (B := permutedShape B σ) τ ρ (permutedBlocks σ π))
    (hτσ_ρ : CocycleAt (ν := ν) (τ * σ) ρ π) :
    CocycleAt (ν := ν) σ (ρ * τ) π := by
  intro A E G hA hE hG s
  have hσπ := permutedBlocks_irreducible_admissible hπ σ
  have hτσπ := permutedBlocks_irreducible_admissible hπ (τ * σ)
  obtain ⟨Q, hQ⟩ := normalizedPresentation_exists (ν := ν) hM hpair hσπ τ
  obtain ⟨C, hC⟩ := normalizedPresentation_exists (ν := ν) hM hpair hτσπ ρ
  obtain ⟨D, hD⟩ := normalizedPresentation_exists (ν := ν) hM hpair hπ (τ * σ)
  let S := permutedParameter σ
  let T := permutedParameter (B := permutedShape B σ) τ
  exact chain_comp_of_left S (permutedParameterCLM σ) (fun _ => rfl)
    (permutedParameter_surjective σ) T (permutedParameterCLM τ) (fun _ => rfl)
    (permutedParameter_surjective τ) A Q C D E G
    (hστ A Q D hA hQ hD) (hτρ Q C E hQ hC hE) (hτσ_ρ D C G hD hC hG) s

end Associativity

private theorem length_mul_simpleReflection_of_ascent {m : ℕ} {i j : Fin m}
    {ρ : Equiv.Perm (Fin m)} (hij : i.val + 1 = j.val) (hasc : ρ i < ρ j) :
    permutationInversionCount m (ρ * simpleReflection i j) =
      permutationInversionCount m ρ + permutationInversionCount m (simpleReflection i j) := by
  have hdesc : (ρ * simpleReflection i j) j < (ρ * simpleReflection i j) i := by
    simpa only [simpleReflection, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right] using hasc
  have h := permutationInversionCount_mul_simpleReflection hij hdesc
  rw [permutationInversionCount_simpleReflection hij]
  simpa [simpleReflection, mul_assoc] using h.symm

set_option maxHeartbeats 4000000 in
/-- The first permutation may be an adjacent transposition even when the two lengths do
not add. In the descending case, reassociate the composition with two copies of that
transposition and use the inverse relation. -/
private theorem cocycleAt_simpleReflection
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (hint : IntegralCocycleStatement.{uF, uV})
    (hinv : NormalizedAdjacentInverseStatement.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {i j : Fin B.length} (hij : i.val + 1 = j.val) (ρ : Equiv.Perm (Fin B.length)) :
    CocycleAt (ν := ν) (simpleReflection i j) ρ π := by
  let t := simpleReflection i j
  have ht : t * t = 1 := by simp [t, simpleReflection]
  have hne : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    omega
  rcases lt_or_gt_of_ne (ρ.injective.ne hne) with hasc | hdesc
  · exact cocycleAt_of_length_additive hint hπ (length_mul_simpleReflection_of_ascent hij hasc)
  · let ρ' := ρ * t
    have hρ' : ρ' * t = ρ := by rw [show ρ' = ρ * t from rfl, mul_assoc, ht, mul_one]
    have hlen : permutationInversionCount B.length (ρ' * t) =
        permutationInversionCount B.length ρ' + permutationInversionCount B.length t := by
      rw [hρ', permutationInversionCount_simpleReflection hij]
      exact (permutationInversionCount_mul_simpleReflection hij hdesc).symm
    have hlen' : permutationInversionCount B.length (ρ' * (t * t)) =
        permutationInversionCount B.length ρ' + permutationInversionCount B.length (t * t) := by
      rw [ht, mul_one, permutationInversionCount_one, add_zero]
    have htt : CocycleAt (ν := ν) t t π := by
      intro A Q D hA hQ hD s
      exact hinv p F ψ ν N B π hπ i j hij.symm A Q D hA hQ hD s
    have htr : CocycleAt (ν := ν) (B := permutedShape B t) t ρ' (permutedBlocks t π) :=
      cocycleAt_of_length_additive hint (permutedBlocks_irreducible_admissible hπ t) hlen
    have hrr : CocycleAt (ν := ν) (t * t) ρ' π :=
      cocycleAt_of_length_additive hint hπ hlen'
    have h := cocycleAt_assoc_left hM hpair hπ htt htr hrr
    rwa [hρ'] at h

set_option maxHeartbeats 4000000 in
private theorem cocycleAt_all
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (hint : IntegralCocycleStatement.{uF, uV})
    (hinv : NormalizedAdjacentInverseStatement.{uF, uV})
    (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (σ τ : Equiv.Perm (Fin B.length)) : CocycleAt (ν := ν) σ τ π := by
  generalize hl : permutationInversionCount B.length σ = l
  induction l using Nat.strong_induction_on generalizing B with
  | h l ih =>
    by_cases hσ : σ = 1
    · subst σ
      apply cocycleAt_of_length_additive hint hπ
      rw [mul_one, permutationInversionCount_one, add_zero]
    · obtain ⟨k, hk, hd⟩ := SegmentFullJacquet.exists_descent_of_ne_one hσ
      let i : Fin B.length := ⟨k, by omega⟩
      let j : Fin B.length := ⟨k + 1, hk⟩
      let t := simpleReflection i j
      let σ₁ := σ * t
      have hσ₁ : σ₁ * t = σ := by simp [σ₁, t, simpleReflection, mul_assoc]
      have hij : i.val + 1 = j.val := rfl
      have hdrop := permutationInversionCount_mul_simpleReflection hij hd
      have hlt : permutationInversionCount B.length σ₁ < l :=
        Nat.lt_of_succ_le ((hdrop.trans hl).le)
      have hlen : permutationInversionCount B.length (σ₁ * t) =
          permutationInversionCount B.length σ₁ + permutationInversionCount B.length t := by
        rw [hσ₁, permutationInversionCount_simpleReflection hij]
        exact hdrop.symm
      have h₁ : CocycleAt (ν := ν) t σ₁ π := cocycleAt_of_length_additive hint hπ hlen
      have h₂ : CocycleAt (ν := ν) (B := permutedShape B t) σ₁ τ (permutedBlocks t π) :=
        ih _ hlt _ _ (permutedBlocks_irreducible_admissible hπ t) _ _ rfl
      have h₃ : CocycleAt (ν := ν) t (τ * σ₁) π :=
        cocycleAt_simpleReflection hM hpair hint hinv hπ hij (τ * σ₁)
      have h := cocycleAt_assoc_right hM hpair hπ h₁ h₂ h₃
      rwa [hσ₁] at h

set_option maxHeartbeats 4000000 in
/-- The normalized composition relation follows from existence of the two kinds of
unnormalized data, length-additive composition of integrals and the adjacent inverse
relation. -/
theorem normalizedCocycleReduction : NormalizedCocycleReductionStatement.{uF, uV} := by
  intro hM hpair hint hinv p _ F ψ ν N B π hπ σ τ A Q G hA hQ hG s
  exact cocycleAt_all (ν := ν) hM hpair hint hinv B π hπ σ τ A Q G hA hQ hG s

end Langlands.NormalizedIntertwining
