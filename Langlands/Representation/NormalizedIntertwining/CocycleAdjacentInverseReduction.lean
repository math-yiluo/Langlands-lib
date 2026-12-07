import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentBridge
import Langlands.Representation.NormalizedIntertwining.CocycleInverse
import Langlands.Representation.NormalizedIntertwining.CocycleReduction
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof

/-! # Reduction of the adjacent inverse to the standard two-block case -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

private theorem adjacentPairParameter_surjective {N : ℕ} (B : BlockShape N)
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

private def IrreducibleAdmissibleBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    {T : F.TopologicalData} {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, uV} T B) : Prop :=
  letI := T.topology
  ∀ a, Representation.IsIrreducible (π a).representation ∧ (π a).IsAdmissible

set_option maxHeartbeats 4000000 in
/-- Inducing in stages transports the standard two-block gamma composition
to every adjacent block swap. -/
theorem adjacentGammaComposition_of_twoBlock
    (htwo : TwoBlockGammaCompositionStatement.{uF, uV}) :
    AdjacentGammaCompositionStatement.{uF, uV} := by
  intro p hp F ψ ν N B π hπ i j hij M₁ M₂ hM₁ hM₂ G₁ G₂ hG₁ hG₂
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
  have hν : SigmaFinite ν.val.measure := inferInstance
  let Q := Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
  let τ : Equiv.Perm (Fin Q.length) := Equiv.swap (0 : Fin 2) (1 : Fin 2)
  let ρ : Blocks.{uF, max uF uV} T Q := adjacentPairBlocks B hij π
  let ρ' : Blocks.{uF, max uF uV} T (permutedShape Q τ) := permutedBlocks τ ρ
  have hρ₀ : ρ (0 : Fin 2) = π i := eq_of_heq (adjacentPairBlocks_apply_heq B hij π 0)
  have hρ₁ : ρ (1 : Fin 2) = π j := eq_of_heq (adjacentPairBlocks_apply_heq B hij π 1)
  have hρ : IrreducibleAdmissibleBlocks ρ := by
    unfold IrreducibleAdmissibleBlocks
    rw [Fin.forall_fin_two]
    constructor
    · rw [hρ₀]
      exact hπ i
    · rw [hρ₁]
      exact hπ j
  have hρ' : IrreducibleAdmissibleBlocks ρ' := fun a => hρ (τ⁻¹ a)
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
  obtain ⟨U, hU, hUn, hUcomp⟩ := htwo p F ψ ν (B.size i) (B.size j)
    (B.positive i) (B.positive j) ρ hρ P₁ P₂ hP₁ hP₂ G₁ G₂ hG₁' hG₂'
  have h₁ := isOpen_dense_regular P₁ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have h₂ := isOpen_dense_regular P₂ (permutedParameter (B := Q) τ)
    (permutedParameterCLM τ) (fun _ => rfl) (permutedParameter_surjective τ)
  have hreg := isOpen_dense_inter h₁ h₂
  let Z := adjacentPairParameterCLM B (i := i) (j := j)
  have hzSurj : Function.Surjective Z := adjacentPairParameter_surjective B hij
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

/-- The two-block gamma identity implies the normalized adjacent inverse. -/
theorem normalizedAdjacentInverseReduction : NormalizedAdjacentInverseReductionStatement.{uF, uV} :=
  fun htwo => normalizedAdjacentInverse_of_gammaComposition (adjacentGammaComposition_of_twoBlock htwo)

end Langlands.NormalizedIntertwining
