import Langlands.Representation.NormalizedIntertwining.CocycleIntegral

/-! # The normalized intertwiner of the identity permutation -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {N : ℕ} {B : BlockShape N} {T : F.TopologicalData}

/-- The identity on induction, with its target indexed by a permutation equal to `1`. -/
def inducedIdentity (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    {σ : Equiv.Perm (Fin B.length)} (hσ : σ = 1) :
    InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s) := by
  subst σ
  let := T.topology
  exact Representation.IntertwiningMap.id (induced T B π s).representation

/-- The numerator for the identity permutation is the denominator times the identity. -/
theorem normalized_num_of_eq_one
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    {σ : Equiv.Perm (Fin B.length)} (hσ : σ = 1)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hP : IsNormalizedPresentation F ψ ν σ π P) (s : Fin B.length → ℂ) :
    P.num s = P.denAt s • inducedIdentity π s hσ := by
  subst σ
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  obtain ⟨L, e, P₀, _, h₀, heq⟩ := hP
  have hinv : permutationInversions B.length (1 : Equiv.Perm (Fin B.length)) = ∅ := by
    ext ⟨i, j⟩
    rw [mem_permutationInversions_iff]
    simp only [Equiv.Perm.one_apply, Finset.notMem_empty, iff_false]
    exact fun hij => lt_asymm hij.1 hij.2
  obtain ⟨c, hc⟩ := h₀
  obtain ⟨hden, hint⟩ := hc s (by simp [hinv])
  have hid : P₀.value s = inducedIdentity π s rfl :=
    intertwiningIntegral_one (T := T) ν.val.measure π s (P₀.value s) hint
  have hnum : P₀.num s = P₀.denAt s • inducedIdentity π s rfl := by
    rw [← hid, RationalFamily.value, smul_smul, mul_inv_cancel₀ hden, one_smul]
  have h := heq s
  rw [normalizingNumerator, normalizingDenominator, hinv, Finset.prod_empty, Finset.prod_empty,
    one_mul, mul_one, hnum, smul_smul, mul_comm (P.denAt s), ← smul_smul] at h
  exact smul_right_injective _ hden h

end Langlands.NormalizedIntertwining
