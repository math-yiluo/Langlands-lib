import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentInverseReduction
import Langlands.Representation.NormalizedIntertwining.CocycleGammaSquareIntegrable
import Langlands.Representation.NormalizedIntertwining.CocycleGammaPairScalar
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof

/-! # Opposite compositions for essentially square-integrable blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Set _root_.Polynomial RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- The coordinates of an adjacent pair of blocks can take any pair of values. -/
theorem adjacentPairParameterCLM_surjective {N : ℕ} (B : BlockShape N)
    {i j : Fin B.length} (hij : i.val + 1 = j.val) :
    Function.Surjective (adjacentPairParameterCLM B (i := i) (j := j)) := by
  intro z
  have hji : j ≠ i := by
    rintro rfl
    omega
  let s : Fin B.length → ℂ := Function.update (Function.update 0 i (z 0)) j (z 1)
  refine ⟨s, ?_⟩
  rw [adjacentPairParameterCLM_apply B hij]
  funext a
  rw [adjacentPairParameter_apply]
  fin_cases a
  · change s i = z 0
    simp only [s, Function.update_of_ne hji.symm, Function.update_self]
  · change s j = z 1
    exact Function.update_self (β := fun _ => ℂ) j (z 1) _

/-- All blocks are irreducible and admissible. -/
private def IrreducibleAdmissibleFamily {N : ℕ} {B : BlockShape N}
    (π : Blocks.{uF, uV} F.canonicalTopologicalData B) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ a, Representation.IsIrreducible (π a).representation ∧ (π a).IsAdmissible

/-- All blocks are irreducible, admissible and essentially square-integrable. -/
private def SquareIntegrableFamily {N : ℕ} {B : BlockShape N}
    (π : Blocks.{uF, uV} F.canonicalTopologicalData B) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ a, Representation.IsIrreducible (π a).representation ∧ (π a).IsAdmissible ∧
    F.canonicalTopologicalData.IsEssentiallySquareIntegrable (π a).representation

set_option maxHeartbeats 4000000 in
/-- Inducing in stages transports the standard two-block gamma composition for
essentially square-integrable blocks to every adjacent swap of essentially
square-integrable blocks. -/
theorem adjacentGammaComposition_of_squareIntegrable
    (hsi : SquareIntegrableTwoBlockGammaCompositionStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsEssentiallySquareIntegrable (π i).representation)
    (i j : Fin B.length) (hij : i.val + 1 = j.val) :
    GammaCompositionFor.{uF, uV} F ψ ν π i j := by
  intro M₁ M₂ hM₁ hM₂ G₁ G₂ hG₁ hG₂
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := isTopologicalRing T
  let := T.secondCountableTopology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := ν.val.isAddHaar
  let := ν.val.regular
  have hν : MeasureTheory.SigmaFinite ν.val.measure := inferInstance
  let Q := Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
  let τ : Equiv.Perm (Fin Q.length) := Equiv.swap (0 : Fin 2) (1 : Fin 2)
  let ρ : Blocks.{uF, max uF uV} T Q := adjacentPairBlocks B hij π
  let ρ' : Blocks.{uF, max uF uV} T (permutedShape Q τ) := permutedBlocks τ ρ
  have hρ₀ : ρ (0 : Fin 2) = π i := eq_of_heq (adjacentPairBlocks_apply_heq B hij π 0)
  have hρ₁ : ρ (1 : Fin 2) = π j := eq_of_heq (adjacentPairBlocks_apply_heq B hij π 1)
  have hρsi : SquareIntegrableFamily F ρ := by
    unfold SquareIntegrableFamily
    rw [Fin.forall_fin_two]
    constructor
    · rw [hρ₀]
      exact hπ i
    · rw [hρ₁]
      exact hπ j
  have hρ : IrreducibleAdmissibleFamily F ρ := fun a => ⟨(hρsi a).1, (hρsi a).2.1⟩
  have hρ' : IrreducibleAdmissibleFamily F ρ' := fun a => hρ (τ⁻¹ a)
  have hG₁' : IsBlockPairGammaFactor.{uF, uV} F ψ ν (ρ 0) (contragredientBlock ρ 1) G₁ := by
    simp only [contragredientBlock, hρ₀, hρ₁]
    exact hG₁
  have hG₂' : IsBlockPairGammaFactor.{uF, uV} F ψ ν (ρ 1) (contragredientBlock ρ 0) G₂ := by
    simp only [contragredientBlock, hρ₀, hρ₁]
    exact hG₂
  obtain ⟨P₁, hP₁⟩ := unnormalizedPresentationExistence_proof.{uF, uV} p F ψ ν
    (B.size i + B.size j) Q ρ hρ τ
  obtain ⟨P₂, hP₂⟩ := unnormalizedPresentationExistence_proof.{uF, uV} p F ψ ν
    (B.size i + B.size j) (permutedShape Q τ) ρ' hρ' τ
  obtain ⟨U, hU, hUn, hUcomp⟩ := hsi p F ψ ν (B.size i) (B.size j)
    (B.positive i) (B.positive j) ρ hρsi P₁ P₂ hP₁ hP₂ G₁ G₂ hG₁' hG₂'
  have h₁ := isOpen_dense_regular P₁ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have h₂ := isOpen_dense_regular P₂ (permutedParameter (B := Q) τ)
    (permutedParameterCLM τ) (fun _ => rfl) (permutedParameter_surjective τ)
  have hreg := isOpen_dense_inter h₁ h₂
  let Z := adjacentPairParameterCLM B (i := i) (j := j)
  have hzSurj : Function.Surjective Z := adjacentPairParameterCLM_surjective B hij
  obtain ⟨z₀, hz₀⟩ := hreg.2.inter_open_nonempty U hU hUn
  obtain ⟨s₀, hs₀⟩ := hzSurj z₀
  refine ⟨Z ⁻¹' (U ∩ _), (hU.inter hreg.1).preimage Z.continuous, ⟨s₀, ?_⟩, ?_⟩
  · change Z s₀ ∈ U ∩ _
    rw [hs₀]
    exact hz₀
  intro s hs hm₁ hm₂
  let z := adjacentPairParameter B hij s
  have hz : Z s = z := adjacentPairParameterCLM_apply B hij s
  have hu : z ∈ U := hz ▸ hs.1
  have hp₁ : P₁.IsRegularAt z := hz ▸ hs.2.1
  have hp₂ : P₂.IsRegularAt (permutedParameter (B := Q) τ z) := hz ▸ hs.2.2
  have hz₀ : z (0 : Fin 2) = s i := adjacentPairParameter_apply B hij s 0
  have hz₁ : z (1 : Fin 2) = s j := adjacentPairParameter_apply B hij s 1
  have hc := hUcomp z hu hp₁ hp₂
  dsimp only at hc
  rw [hz₀, hz₁] at hc
  exact adjacentScalar_of_pairScalar B hij π M₁ M₂ P₁ P₂ ν.val hν hM₁ hM₂ hP₁ hP₂
    s _ hm₁ hm₂ hp₁ hp₂ hc

/-- Irreducible admissible representations `A` and `D` of positive ranks have a
block gamma factor for the pair `(A, D̃)`. -/
theorem exists_isBlockPairGammaFactor_contragredient {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (A : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (D : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (hA : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible A.representation ∧ A.IsAdmissible)
    (hD : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible D.representation ∧ D.IsAdmissible) :
    letI := F.canonicalTopologicalData.topology
    letI : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
      fun k => F.canonicalTopologicalData.generalLinearTopologicalGroup k
    ∃ G, IsBlockPairGammaFactor.{uF, uV} F ψ ν A D.contragredient G := by
  let := F.canonicalTopologicalData.topology
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => F.canonicalTopologicalData.generalLinearTopologicalGroup k
  have hA' : Representation.IsIrreducible A.contragredient.representation ∧
      A.contragredient.IsAdmissible := by
    have hG := GeneralLinear.compactOpen_cofinal F F.canonicalTopologicalData n
    exact ⟨(SmoothRep.isIrreducible_contragredient_iff hG A hA.2).mpr hA.1,
      (SmoothRep.isAdmissible_contragredient_iff hG A).mpr hA.2⟩
  have hD' : Representation.IsIrreducible D.contragredient.representation ∧
      D.contragredient.IsAdmissible := by
    have hG := GeneralLinear.compactOpen_cofinal F F.canonicalTopologicalData t
    exact ⟨(SmoothRep.isIrreducible_contragredient_iff hG D hD.2).mpr hD.1,
      (SmoothRep.isAdmissible_contragredient_iff hG D).mpr hD.2⟩
  obtain ⟨P, e, hP, he⟩ := exists_blockPairFactors F ψ ν hn ht A D.contragredient hA hD'
  obtain ⟨Pd, -, hPd, -⟩ := exists_blockPairFactors F ψ ν ht hn D A.contragredient hD hA'
  obtain ⟨G, hG, -⟩ := exists_blockPairGammaFactor_of_factors F ψ ν A D hD.2 hP hPd he
  exact ⟨G, hG⟩

variable {F ψ ν} {N : ℕ} {B : BlockShape N}

set_option maxHeartbeats 4000000 in
/-- **Opposite compositions for essentially square-integrable blocks.** Let all blocks
be irreducible, admissible and essentially square-integrable, and let `Γ k l` be a
block gamma factor of `(π_k, π̃_l)` for `k ≠ l`. If the standard two-block gamma
composition holds for essentially square-integrable blocks, then for `ρσ = 1` the
composite `M(ρ, σπ, σs) ∘ M(σ, π, s)` is the identity on a dense open set after
multiplication by the product, over the inversions `(k, l)` of `σ`, of
`Γ_{lk}(q^{-(s_l - s_k)}) Γ_{kl}(q^{-(s_k - s_l)})`. -/
theorem inverseScalarOn_of_squareIntegrable
    (hsi : SquareIntegrableTwoBlockGammaCompositionStatement.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsEssentiallySquareIntegrable (π i).representation)
    (Γ : Fin B.length → Fin B.length → RationalFunctions)
    (hΓ : ∀ k l, k ≠ l → letI := F.canonicalTopologicalData.topology
      IsBlockPairGammaFactor.{uF, uV} F ψ ν (π k) (contragredientBlock π l) (Γ k l))
    (σ ρ : Equiv.Perm (Fin B.length)) (h : ρ * σ = 1) :
    InverseScalarOn (ν := ν) σ ρ h π (fun s => ∏ kl ∈ permutationInversions B.length σ,
      (RatFunc.eval (RingHom.id ℂ)
          (spectralPoint F.canonicalTopologicalData.residueCardinality (s kl.2 - s kl.1))
          (Γ kl.2 kl.1) *
        RatFunc.eval (RingHom.id ℂ)
          (spectralPoint F.canonicalTopologicalData.residueCardinality (s kl.1 - s kl.2))
          (Γ kl.1 kl.2))) := by
  let q := F.canonicalTopologicalData.residueCardinality
  let κ : Fin B.length → Fin B.length → ℂ → ℂ := fun k l z =>
    RatFunc.eval (RingHom.id ℂ) (spectralPoint q (-z)) (Γ l k) *
      RatFunc.eval (RingHom.id ℂ) (spectralPoint q z) (Γ k l)
  have hπ' : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
    fun i => ⟨(hπ i).1, (hπ i).2.1⟩
  have hadj : ∀ (w : Equiv.Perm (Fin B.length)) (k l : Fin B.length), k.val + 1 = l.val →
      InverseScalarOn (ν := ν) (B := permutedShape B w) (Equiv.swap k l) (Equiv.swap k l)
        (Equiv.swap_mul_self k l) (permutedBlocks w π)
        (fun s' => κ (w⁻¹ k) (w⁻¹ l) (s' k - s' l)) := by
    intro w k l hkl
    have hkl' : k ≠ l := fun e => by rw [e] at hkl; omega
    have hw : w⁻¹ k ≠ w⁻¹ l := fun e => hkl' (w⁻¹.injective e)
    have hG := adjacentGammaComposition_of_squareIntegrable F ψ ν hsi (B := permutedShape B w)
      (permutedBlocks w π) (fun a => hπ (w⁻¹ a)) k l hkl
    have H := inverseScalarOn_of_gammaComposition (B := permutedShape B w)
      unnormalizedPresentationExistence_proof.{uF, uV} (π := permutedBlocks w π)
      (fun a => hπ' (w⁻¹ a)) hkl' hG (hΓ (w⁻¹ k) (w⁻¹ l) hw) (hΓ (w⁻¹ l) (w⁻¹ k) hw.symm)
    refine InverseScalarOn.congr (ν := ν) (B := permutedShape B w) (Equiv.swap_mul_self k l) rfl (fun s' => ?_) H
    change _ = RatFunc.eval (RingHom.id ℂ) (spectralPoint q (-(s' k - s' l))) _ * _
    rw [neg_sub]
  have H := inverseScalarOn_telescope (ν := ν) integralCocycle.{uF, uV}
    unnormalizedPresentationExistence_proof.{uF, uV} hπ' κ hadj σ ρ h
  refine InverseScalarOn.congr h rfl (fun s => Finset.prod_congr rfl fun kl _ => ?_) H
  change RatFunc.eval (RingHom.id ℂ) (spectralPoint q (-(s kl.1 - s kl.2))) _ * _ = _
  rw [neg_sub]

section Everywhere

variable (T : F.TopologicalData)

/-- The product, over the inversions `(k, l)` of `σ`, of `P_{lk}(q^{-(s_l - s_k)})` and
`P_{kl}(q^{-(s_k - s_l)})`, as a regular function of `s`. -/
def inversionPairRegular {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : Fin m → Fin m → ℂ[X]) :
    RegularFunction T (Fin m) :=
  ∏ kl ∈ permutationInversions m σ,
    aeval (pairRegular T kl.2 kl.1 1) (P kl.2 kl.1) * aeval (pairRegular T kl.1 kl.2 1) (P kl.1 kl.2)

theorem regularEval_inversionPairRegular {m : ℕ} (σ : Equiv.Perm (Fin m))
    (P : Fin m → Fin m → ℂ[X]) (s : Fin m → ℂ) :
    regularEval T (inversionPairRegular T σ P) s = ∏ kl ∈ permutationInversions m σ,
      (P kl.2 kl.1).eval (spectralPoint T.residueCardinality (s kl.2 - s kl.1)) *
        (P kl.1 kl.2).eval (spectralPoint T.residueCardinality (s kl.1 - s kl.2)) := by
  simp only [inversionPairRegular, regularEval_prod, regularEval_mul, regularEval_aeval,
    regularEval_pairRegular, zpow_one]

/-- Let `g` label indices by coordinates, and let `S` be a finite set of pairs `(k, l)`
with `g k ≠ g l` and `P_{kl}, P_{lk} ≠ 0`. The product over `S` of the values
`P_{lk}(q^{-(s_{g l} - s_{g k})})` and `P_{kl}(q^{-(s_{g k} - s_{g l})})` is nonzero on a
dense open set of parameters `s`. -/
theorem isOpen_dense_prod_pair_ne_zero {m : ℕ} {κ : Type*} (g : κ → Fin m)
    (S : Finset (κ × κ)) (hS : ∀ kl ∈ S, g kl.1 ≠ g kl.2) (P : κ → κ → ℂ[X])
    (hP : ∀ kl ∈ S, P kl.1 kl.2 ≠ 0 ∧ P kl.2 kl.1 ≠ 0) :
    IsOpen {s : Fin m → ℂ | ∏ kl ∈ S,
      (P kl.2 kl.1).eval (spectralPoint T.residueCardinality (s (g kl.2) - s (g kl.1))) *
        (P kl.1 kl.2).eval (spectralPoint T.residueCardinality (s (g kl.1) - s (g kl.2))) ≠ 0} ∧
    Dense {s : Fin m → ℂ | ∏ kl ∈ S,
      (P kl.2 kl.1).eval (spectralPoint T.residueCardinality (s (g kl.2) - s (g kl.1))) *
        (P kl.1 kl.2).eval (spectralPoint T.residueCardinality (s (g kl.1) - s (g kl.2))) ≠ 0} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true]
    exact ⟨isOpen_univ, dense_univ⟩
  | insert a S ha ih =>
    have haS := Finset.mem_insert_self a S
    have h := isOpen_dense_inter (isOpen_dense_inter
      (isOpen_dense_eval_pair_ne_zero T (hS a haS).symm (hP a haS).2)
      (isOpen_dense_eval_pair_ne_zero T (hS a haS) (hP a haS).1))
      (ih (fun kl hkl => hS kl (Finset.mem_insert_of_mem hkl))
        (fun kl hkl => hP kl (Finset.mem_insert_of_mem hkl)))
    have hset : {s : Fin m → ℂ | ∏ kl ∈ insert a S,
        (P kl.2 kl.1).eval (spectralPoint T.residueCardinality (s (g kl.2) - s (g kl.1))) *
          (P kl.1 kl.2).eval (spectralPoint T.residueCardinality (s (g kl.1) - s (g kl.2))) ≠ 0} =
        ({s : Fin m → ℂ | (P a.2 a.1).eval
            (spectralPoint T.residueCardinality (s (g a.2) - s (g a.1))) ≠ 0} ∩
          {s : Fin m → ℂ | (P a.1 a.2).eval
            (spectralPoint T.residueCardinality (s (g a.1) - s (g a.2))) ≠ 0}) ∩
        {s : Fin m → ℂ | ∏ kl ∈ S,
          (P kl.2 kl.1).eval (spectralPoint T.residueCardinality (s (g kl.2) - s (g kl.1))) *
            (P kl.1 kl.2).eval
              (spectralPoint T.residueCardinality (s (g kl.1) - s (g kl.2))) ≠ 0} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.prod_insert ha, mul_ne_zero_iff]
    rw [hset]
    exact h

omit [Fact p.Prime] in
/-- On the locus where the denominators do not vanish, the product of the pair gamma
values times the product of the denominators is the product of the numerators. -/
theorem prod_pairGamma_mul_eq (q : ℕ) {m : ℕ} (S : Finset (Fin m × Fin m))
    (Γ : Fin m → Fin m → RationalFunctions) (s : Fin m → ℂ)
    (h : ∏ kl ∈ S, (Γ kl.2 kl.1).denom.eval (spectralPoint q (s kl.2 - s kl.1)) *
      (Γ kl.1 kl.2).denom.eval (spectralPoint q (s kl.1 - s kl.2)) ≠ 0) :
    (∏ kl ∈ S, (RatFunc.eval (RingHom.id ℂ) (spectralPoint q (s kl.2 - s kl.1)) (Γ kl.2 kl.1) *
        RatFunc.eval (RingHom.id ℂ) (spectralPoint q (s kl.1 - s kl.2)) (Γ kl.1 kl.2))) *
      (∏ kl ∈ S, (Γ kl.2 kl.1).denom.eval (spectralPoint q (s kl.2 - s kl.1)) *
        (Γ kl.1 kl.2).denom.eval (spectralPoint q (s kl.1 - s kl.2))) =
      ∏ kl ∈ S, (Γ kl.2 kl.1).num.eval (spectralPoint q (s kl.2 - s kl.1)) *
        (Γ kl.1 kl.2).num.eval (spectralPoint q (s kl.1 - s kl.2)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun kl hkl => ?_
  have hne := Finset.prod_ne_zero_iff.mp h kl hkl
  change ((Γ kl.2 kl.1).num.eval _ / (Γ kl.2 kl.1).denom.eval _ *
    ((Γ kl.1 kl.2).num.eval _ / (Γ kl.1 kl.2).denom.eval _)) * _ = _
  rw [div_mul_div_comm, div_mul_cancel₀ _ hne]

end Everywhere

set_option maxHeartbeats 4000000 in
/-- **The opposite composition at every regular parameter.** Under the hypotheses of
`inverseScalarOn_of_squareIntegrable`, let `b` and `a` be the products over the inversions
`(k, l)` of `σ` of the numerators, respectively the denominators, of the pair gamma
factors `Γ_{lk}` and `Γ_{kl}`, evaluated at `q^{-(s_l - s_k)}` and `q^{-(s_k - s_l)}`. Then
`b(s) · M(ρ, σπ, σs) ∘ M(σ, π, s) = a(s) · id` at every `s` where both self-dual
presentations are regular. -/
theorem smul_comp_eq_of_squareIntegrable
    (hsi : SquareIntegrableTwoBlockGammaCompositionStatement.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsEssentiallySquareIntegrable (π i).representation)
    (Γ : Fin B.length → Fin B.length → RationalFunctions)
    (hΓ : ∀ k l, k ≠ l → letI := F.canonicalTopologicalData.topology
      IsBlockPairGammaFactor.{uF, uV} F ψ ν (π k) (contragredientBlock π l) (Γ k l))
    {σ ρ : Equiv.Perm (Fin B.length)} (h : ρ * σ = 1)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) ρ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) ρ))
    (hP : IsSelfDualUnnormalizedPresentation F ψ ν σ π P)
    (hQ : IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape B σ) ρ
      (permutedBlocks σ π) Q)
    (s : Fin B.length → ℂ) (hs₁ : P.IsRegularAt s)
    (hs₂ : Q.IsRegularAt (permutedParameter σ s)) :
    regularEval F.canonicalTopologicalData
        (inversionPairRegular F.canonicalTopologicalData σ fun k l => (Γ k l).num) s •
        (Q.value (permutedParameter σ s)).comp (P.value s) =
      regularEval F.canonicalTopologicalData
        (inversionPairRegular F.canonicalTopologicalData σ fun k l => (Γ k l).denom) s •
        inducedIdentity π s h := by
  let T := F.canonicalTopologicalData
  have hπ' : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
    fun i => ⟨(hπ i).1, (hπ i).2.1⟩
  have H := inverseScalarOn_of_squareIntegrable hsi hπ Γ hΓ σ ρ h
  have hinv : ∀ kl ∈ permutationInversions B.length σ, kl.1 ≠ kl.2 := fun kl hkl =>
    ((mem_permutationInversions_iff (n := B.length) σ kl).mp hkl).1.ne
  refine smul_comp_eq_of_inverseScalarOn unnormalizedPresentationExistence_proof.{uF, uV} hπ' h H
    _ _ ?_ ?_ ?_ P Q hP hQ s hs₁ hs₂
  · obtain ⟨t, ht⟩ := (isOpen_dense_prod_pair_ne_zero T id _ hinv (fun k l => (Γ k l).denom)
      fun kl _ => ⟨RatFunc.denom_ne_zero _, RatFunc.denom_ne_zero _⟩).2.nonempty
    exact ⟨t, by rw [regularEval_inversionPairRegular]; exact ht⟩
  · obtain ⟨t, ht⟩ := (isOpen_dense_prod_pair_ne_zero T id _ hinv (fun k l => (Γ k l).num)
      fun kl hkl => ⟨RatFunc.num_ne_zero (isBlockPairGammaFactor_ne_zero F (hΓ _ _ (hinv kl hkl))),
        RatFunc.num_ne_zero (isBlockPairGammaFactor_ne_zero F
          (hΓ _ _ (hinv kl hkl).symm))⟩).2.nonempty
    exact ⟨t, by rw [regularEval_inversionPairRegular]; exact ht⟩
  · intro t ht
    rw [regularEval_inversionPairRegular] at ht ⊢
    rw [regularEval_inversionPairRegular]
    exact prod_pairGamma_mul_eq _ _ Γ t ht

end Langlands.NormalizedIntertwining
