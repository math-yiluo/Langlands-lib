import Langlands.Representation.NormalizedIntertwining.BlockDiagonalFamily
import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness
import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.NormalizedIntertwining.RestrictedCocycle

/-!
# Normalized presentations in stages for block-diagonal permutations

The pair factors of the inner permutations give pair factors of the block-diagonal permutation,
its normalizing numerator and denominator are the products of the inner ones, and the family
in stages built from normalized presentations of the inner operators is a normalized
presentation of the block-diagonal operator. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section PairFactors

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (σ : ∀ g, Equiv.Perm (Fin (S g).length))

local notation "e" => B.flattenBlockEquiv S
local notation "w" => blockDiagonalPermutation B S σ

/-- Pair data on the flattened list from pair data inside each outer block; pairs of different
outer blocks get the default value. -/
def flatPairData {α : Type*} (d : α) (L : ∀ g, Fin (S g).length → Fin (S g).length → α) :
    Fin (B.flatten S).length → Fin (B.flatten S).length → α :=
  fun k k' =>
    if h : ((B.flattenBlockEquiv S).symm k').1 = ((B.flattenBlockEquiv S).symm k).1 then
      L ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2
        (h ▸ ((B.flattenBlockEquiv S).symm k').2)
    else d

theorem flatPairData_apply {α : Type*} (d : α) (L : ∀ g, Fin (S g).length → Fin (S g).length → α)
    (g : Fin B.length) (a b : Fin (S g).length) :
    flatPairData B S d L (e ⟨g, a⟩) (e ⟨g, b⟩) = L g a b := by
  unfold flatPairData
  have h1 : (B.flattenBlockEquiv S).symm (e ⟨g, a⟩) = ⟨g, a⟩ := Equiv.symm_apply_apply _ _
  have h2 : (B.flattenBlockEquiv S).symm (e ⟨g, b⟩) = ⟨g, b⟩ := Equiv.symm_apply_apply _ _
  generalize (B.flattenBlockEquiv S).symm (e ⟨g, a⟩) = q at h1 ⊢
  generalize (B.flattenBlockEquiv S).symm (e ⟨g, b⟩) = q' at h2 ⊢
  subst h1 h2
  simp

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

theorem normalizingNumerator_blockDiagonal (L : ∀ g, Fin (S g).length → Fin (S g).length → Polynomial ℂ)
    (u' : Fin (B.flatten S).length → ℂ) :
    normalizingNumerator T w (flatPairData B S 1 L) u' =
      ∏ g, normalizingNumerator T (σ g) (L g) (unflatParameter B S u' g) := by
  unfold normalizingNumerator
  rw [prod_blockDiagonal_inversions B S σ]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun ab _ => ?_
  rw [flatPairData_apply]
  rfl

theorem normalizingDenominator_blockDiagonal
    (L : ∀ g, Fin (S g).length → Fin (S g).length → Polynomial ℂ)
    (ε : ∀ g, Fin (S g).length → Fin (S g).length → ℂˣ × ℤ)
    (u' : Fin (B.flatten S).length → ℂ) :
    normalizingDenominator T w (flatPairData B S 1 L) (flatPairData B S (1, 0) ε) u' =
      ∏ g, normalizingDenominator T (σ g) (L g) (ε g) (unflatParameter B S u' g) := by
  unfold normalizingDenominator
  rw [prod_blockDiagonal_inversions B S σ]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun ab _ => ?_
  rw [flatPairData_apply, flatPairData_apply]
  rfl

end PairFactors

section ParameterCast

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}

theorem exists_isIntertwiningIntegral_of_eq [MeasurableSpace F.Carrier]
    (μ : MeasureTheory.Measure F.Carrier) {D : BlockShape N} (τ : Blocks.{uF, uV} T D)
    (ρ : Equiv.Perm (Fin D.length)) {s s' : Fin D.length → ℂ} (h : s = s')
    (hA : ∃ A, IsIntertwiningIntegral μ ρ τ s' A) : ∃ A, IsIntertwiningIntegral μ ρ τ s A := by
  subst h
  exact hA

theorem parameterCast_conj_eq [MeasurableSpace F.Carrier]
    {μ : MeasureTheory.Measure F.Carrier} {D : BlockShape N} {τ : Blocks.{uF, uV} T D}
    {ρ : Equiv.Perm (Fin D.length)} {s s' : Fin D.length → ℂ} (h : s = s')
    {A : InducedMap T D τ s (permutedBlocks ρ τ) (permutedParameter ρ s)}
    {A' : InducedMap T D τ s' (permutedBlocks ρ τ) (permutedParameter ρ s')}
    (hA : IsIntertwiningIntegral μ ρ τ s A) (hA' : IsIntertwiningIntegral μ ρ τ s' A') :
    letI := T.topology
    (inducedCast T rfl HEq.rfl (heq_of_eq (congrArg (permutedParameter ρ) h))).toIntertwiningMap.comp
      (A.comp (inducedCast T rfl HEq.rfl (heq_of_eq h.symm)).toIntertwiningMap) = A' := by
  subst h
  exact IsIntertwiningIntegral.unique hA hA'

end ParameterCast

section InducedSmul

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π π' : Blocks.{uF, uV} T B}

theorem inducedBlockMap_smul (c : Fin B.length → ℂ)
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    (s : Fin B.length → ℂ) :
    inducedBlockMap (fun i => c i • a i) s = (∏ i, c i) • inducedBlockMap a s := by
  let := T.topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change PiTensorProduct.map (fun i => (c i • a i).toLinearMap) (inducedEval f g) =
    (∏ i, c i) • PiTensorProduct.map (fun i => (a i).toLinearMap) (inducedEval f g)
  have h := (PiTensorProduct.mapMultilinear ℂ (fun i => (π i : Type uV))
    (fun i => (π' i : Type uV))).map_smul_univ c (fun i => (a i).toLinearMap)
  exact LinearMap.congr_fun h (inducedEval f g)

end InducedSmul

section Chamber

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))
  (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))

local notation "w" => blockDiagonalPermutation B S σ

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- Where the inner numerators are scalar multiples of convergent inner integrals, the numerator
in stages is the corresponding scalar multiple of the convergent integral of the block-diagonal
permutation. -/
theorem stagesNumerator_smul_eq_of_integral [MeasurableSpace F.Carrier]
    (hF : letI := T.topology; BorelSpace F.Carrier) (μ : MeasureTheory.Measure F.Carrier)
    [MeasureTheory.SigmaFinite μ]
    (hδ : letI := T.topology; ∀ g j, (δ g j).IsAdmissible)
    (t : Fin (B.flatten S).length → ℂ) (c d : Fin B.length → ℂ)
    (A : ∀ g, InducedMap T (S g) (δ g) (unflatParameter B S t g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (unflatParameter B S t g)))
    (hA : ∀ g, IsIntertwiningIntegral μ (σ g) (δ g) (unflatParameter B S t g) (A g))
    (hQA : ∀ g, c g • (Q g).num (unflatParameter B S t g) = d g • A g)
    (Af : InducedMap T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) t
      (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ)) (permutedParameter w t))
    (hAf : IsIntertwiningIntegral μ w (Parabolic.flattenedSmoothFamily F T B S δ) t Af) :
    (∏ g, c g) • stagesNumerator T B S δ σ Q t = (∏ g, d g) • Af := by
  let := T.topology
  let v := unflatParameter B S t
  have ht := flatParameter_unflat B S t
  obtain ⟨Af', hAf'⟩ := exists_isIntertwiningIntegral_of_eq μ
    (Parabolic.flattenedSmoothFamily F T B S δ) w ht ⟨Af, hAf⟩
  have hconj := parameterCast_conj_eq ht hAf' hAf
  let CS := coarseStagesEquiv T B S δ v
  let CS' := coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
  let TC := blockDiagonalTargetCast T B S δ σ v
  have hY (f) : TC (CS' (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => A g) 0 (CS.symm f))) = Af' f := by
    have h := blockDiagonal_integral_inStages T B S δ σ hF μ v hδ A hA Af' hAf' (CS.symm f)
    rw [Representation.Equiv.apply_symm_apply] at h
    exact h.symm
  have hInd : (∏ g, c g) • inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q g).num (v g)) 0 =
      (∏ g, d g) • inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => A g) 0 := by
    rw [← inducedBlockMap_smul, ← inducedBlockMap_smul]
    exact congrArg (fun a => inducedBlockMap a 0) (funext hQA)
  rw [← hconj]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change (∏ g, c g) • familyCastOut T B S δ σ t (TC (CS' (inducedBlockMap (B := B)
      (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q g).num (v g)) 0 (CS.symm (familyCastIn T B S δ t f))))) =
    (∏ g, d g) • familyCastOut T B S δ σ t (Af' (familyCastIn T B S δ t f))
  rw [← hY]
  let x := CS.symm (familyCastIn T B S δ t f)
  have hx := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hInd) x
  change (∏ g, c g) • (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q g).num (v g)) 0 x) =
    (∏ g, d g) • (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => A g) 0 x) at hx
  rw [← map_smul, ← map_smul, ← map_smul, hx, map_smul, map_smul, map_smul]

end Chamber

section Normalized

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length))

local notation "w" => blockDiagonalPermutation B S σ

/-- The pair factors of the inner permutations are pair factors of the block-diagonal
permutation. -/
theorem isInversionPairFactors_blockDiagonal
    (L : ∀ g, Fin (S g).length → Fin (S g).length → Polynomial ℂ)
    (ε : ∀ g, Fin (S g).length → Fin (S g).length → ℂˣ × ℤ)
    (hL : ∀ g, IsInversionPairFactors.{uF, uV} F ψ ν (σ g) (δ g) (L g) (ε g)) :
    IsInversionPairFactors.{uF, uV} F ψ ν w
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (flatPairData B S 1 L) (flatPairData B S (1, 0) ε) := by
  rintro ⟨k, k'⟩ hkk
  obtain ⟨⟨i, a⟩, rfl⟩ := (B.flattenBlockEquiv S).surjective k
  obtain ⟨⟨j, b⟩, rfl⟩ := (B.flattenBlockEquiv S).surjective k'
  obtain ⟨hij, hab, hσ⟩ := (mem_blockDiagonal_inversions_iff B S σ i j a b).mp hkk
  subst hij
  have hmem : (a, b) ∈ permutationInversions (S i).length (σ i) :=
    (mem_permutationInversions_iff _ _ _).mpr ⟨hab, hσ⟩
  change IsBlockPairLPolynomial.{uF, uV} F ψ ν _ _ (flatPairData B S 1 L _ _) ∧
    IsBlockPairEpsilonFactor.{uF, uV} F ψ ν _ _ (flatPairData B S (1, 0) ε _ _)
  rw [flatPairData_apply, flatPairData_apply]
  have key : ∀ q q' : (g : Fin B.length) × Fin (S g).length, q = ⟨i, a⟩ → q' = ⟨i, b⟩ →
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (δ q.1 q.2) (contragredientBlock (δ q'.1) q'.2)
          (L i a b) ∧
        IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (δ q.1 q.2) (contragredientBlock (δ q'.1) q'.2)
          (ε i a b) := by
    rintro q q' rfl rfl
    exact hL i (a, b) hmem
  exact key _ _ (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)

private theorem smul_cancel {M : Type*} [AddCommGroup M] [Module ℂ M] {a : ℂ} (ha : a ≠ 0)
    {x y : M} (h : a • x = a • y) : x = y := by
  have h' := congrArg (a⁻¹ • ·) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h'

set_option maxHeartbeats 4000000 in
/-- The family in stages of normalized presentations of the inner operators is a normalized
presentation of the operator of the block-diagonal permutation. -/
theorem isNormalizedPresentation_stagesFamily
    (hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g)) :
    IsNormalizedPresentation F ψ ν w
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (stagesFamily F.canonicalTopologicalData B S δ σ Q) := by
  let T₀ := F.canonicalTopologicalData
  let := T₀.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hB : BorelSpace F.Carrier := ⟨rfl⟩
  let := PadicField.TopologicalData.valuativeRel T₀
  let := PadicField.TopologicalData.localField T₀
  have : SecondCountableTopology F.Carrier := PadicField.TopologicalData.secondCountableTopology T₀
  have : MeasureTheory.SigmaFinite ν.val.measure := inferInstance
  choose L ε Q0 hL hQ0 hrel using hQ
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence_proof.{uF, uV} p F ψ ν _ (B.flatten S)
    (Parabolic.flattenedSmoothFamily F T₀ B S δ) (fun k => hδ _ _) w
  have hLf := isInversionPairFactors_blockDiagonal ψ ν B S δ σ L ε hL
  refine ⟨flatPairData B S 1 L, flatPairData B S (1, 0) ε, P₀, hLf, hP₀, ?_⟩
  have hb := exists_normalizingNumerator_mul_denAt_ne_zero hLf hP₀
  let R := normalizedScale (flatPairData B S 1 L) (flatPairData B S (1, 0) ε) P₀ hb
  obtain ⟨c₀, hc₀⟩ := id hP₀
  choose cg hcg using hQ0
  obtain ⟨M, hM⟩ := (Set.finite_range cg).bddAbove
  let C := max c₀ M
  obtain ⟨t₀, ht₀⟩ := exists_inversionChamber w C
  have hcross := (stagesFamily T₀ B S δ σ Q).cross_eq_of_eventually_cross_eq R (t₀ := t₀) ?_
  · intro s
    have h := hcross s
    rw [normalizedScale_denAt, normalizedScale_num, smul_smul] at h
    exact h
  filter_upwards [(isOpen_inversionChamber w C).mem_nhds ht₀] with t ht
  rw [normalizedScale_denAt, normalizedScale_num]
  let v := unflatParameter B S t
  have hin (g : Fin B.length) : ∀ ab ∈ permutationInversions (S g).length (σ g),
      cg g < (v g ab.1 - v g ab.2).re := by
    intro ab hab
    have hab' := (mem_permutationInversions_iff _ _ _).mp hab
    have hmem := (mem_blockDiagonal_inversions_iff B S σ g g ab.1 ab.2).mpr ⟨rfl, hab'.1, hab'.2⟩
    exact ((hM (Set.mem_range_self g)).trans (le_max_right c₀ M)).trans_lt (ht _ hmem)
  have hreg (g : Fin B.length) := (hcg g (v g) (hin g)).1
  have hint (g : Fin B.length) := (hcg g (v g) (hin g)).2
  obtain ⟨hP₀reg, hP₀int⟩ := hc₀ t fun ij hij => (le_max_left c₀ M).trans_lt (ht ij hij)
  have hQA (g : Fin B.length) :
      normalizingNumerator T₀ (σ g) (L g) (v g) • (Q g).num (v g) =
        ((Q g).denAt (v g) * normalizingDenominator T₀ (σ g) (L g) (ε g) (v g)) •
          (Q0 g).value (v g) := by
    have h := hrel g (v g)
    rw [(Q0 g).num_eq_smul_value (hreg g), smul_smul, mul_comm _ ((Q0 g).denAt (v g)),
      ← smul_smul, mul_comm _ ((Q0 g).denAt (v g)), ← smul_smul] at h
    exact smul_cancel (hreg g) h
  have hS := stagesNumerator_smul_eq_of_integral T₀ B S δ σ Q hB ν.val.measure
    (fun g j => (hδ g j).2) t _ _ (fun g => (Q0 g).value (v g)) hint hQA (P₀.value t) hP₀int
  change (normalizingNumerator T₀ w (flatPairData B S 1 L) t * P₀.denAt t) •
      stagesNumerator T₀ B S δ σ Q t =
    (stagesFamily T₀ B S δ σ Q).denAt t •
      (normalizingDenominator T₀ w (flatPairData B S 1 L) (flatPairData B S (1, 0) ε) t •
        P₀.num t)
  rw [normalizingNumerator_blockDiagonal, normalizingDenominator_blockDiagonal, stagesFamily_denAt,
    P₀.num_eq_smul_value hP₀reg, mul_comm, ← smul_smul, hS, smul_smul, smul_smul, smul_smul,
    Finset.prod_mul_distrib]
  congr 1
  ring

end Normalized

end Langlands.NormalizedIntertwining
