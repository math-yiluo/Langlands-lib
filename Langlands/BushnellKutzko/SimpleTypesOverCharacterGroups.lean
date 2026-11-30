import Langlands.BushnellKutzko.HeisenbergRepresentationProof
import Langlands.BushnellKutzko.SimpleCharacterInvariantsProof
import Langlands.BushnellKutzko.ConjugateRepresentationTransport
import Langlands.BushnellKutzko.SimpleCharacterUnitIntertwining

/-! # Groups attached to a common simple character -/

noncomputable section

open ValuativeRel Langlands.Group.RelativeWeyl
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "J[" S "," q "]" => simpleJ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" S "," q "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q) 0

private theorem levelZero_outer_le (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple)
    (q : S.DefiningSequenceChoice) :
    simpleCharacterIntertwiningFactor S q 0 ⊆ (J₁[S,q] : Set G) := by
  classical
  by_cases hb : elementAlgebra S.b = ⊥
  · rw [simpleCharacterIntertwiningFactor, ite_eq_left hb, Set.singleton_subset_iff]
    exact one_mem _
  · obtain ⟨r, hrpos, _, hcrit⟩ := criticalDepth_of_simple S hr hs q hb
    rw [simpleCharacterIntertwiningFactor_eq_cutoffJ_of_le S hr hs q hcrit hrpos (Nat.zero_le _)]
    exact simpleJGroup_antitone S.chain S.n S.b q.tail (by omega)

/-- The level-zero character normalizer is `J¹` times the relative order normalizer. -/
theorem characterNormalizer_eq_simpleJOne_mul
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF) (S : Stratum 𝒪[F] F V)
    (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {θ : H[S,q] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q]) :
    characterNormalizer θ = (J₁[S,q] : Set G) * (relativeOrderNormalizer S.chain S.b : Set G) := by
  have hn : (0 : ℤ) < S.n := hr ▸ S.r_lt_n
  have hc : ((0 : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b :=
    hr ▸ CentralizerResidue.lt_simpleCriticalDepth_of_isSimple hs
  have hN := (simpleCharacterIntertwining F V ψF hψ S hr hs q 0 hn hc θ hθ).2
  have hJ := simpleJ_le_characterNormalizerSubgroup ψF hψ S hr hs q 0 hn hc hθ
  apply Set.Subset.antisymm
  · rw [hN]
    exact Set.mul_subset_mul (levelZero_outer_le S hr hs q) subset_rfl
  · rintro x ⟨j, hj, k, hk, rfl⟩
    apply (characterNormalizerSubgroup θ).mul_mem
    · exact hJ (simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail hj)
    · change k ∈ characterNormalizer θ
      rw [hN]
      exact ⟨1, one_mem_simpleCharacterIntertwiningFactor S q 0, k, hk, one_mul k⟩

/-- Intersecting the normalizer formula of BK93 (3.3.17) with the order units gives `J`,
as in the proof of BK94 (3.4). -/
theorem simpleJ_eq_unit_inf_characterNormalizer
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF) (S : Stratum 𝒪[F] F V)
    (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {θ : H[S,q] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q]) :
    J[S,q] = S.chain.unitFiltration 0 ⊓ characterNormalizerSubgroup θ := by
  have hn : (0 : ℤ) < S.n := hr ▸ S.r_lt_n
  have hc : ((0 : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b :=
    hr ▸ CentralizerResidue.lt_simpleCriticalDepth_of_isSimple hs
  refine le_antisymm (le_inf (simpleJGroup_le_unitFiltration _ _ _ _ _)
    (simpleJ_le_characterNormalizerSubgroup ψF hψ S hr hs q 0 hn hc hθ)) ?_
  rintro x ⟨hx, hxN⟩
  change x ∈ characterNormalizer θ at hxN
  rw [characterNormalizer_eq_simpleJOne_mul ψF hψ S hr hs q hθ] at hxN
  obtain ⟨y, hy, b, hb, rfl⟩ := hxN
  have hyJ : y ∈ J[S,q] := simpleJGroup_one_le_simpleJ _ _ _ _ hy
  have hyU : y ∈ S.chain.unitFiltration 0 := simpleJGroup_le_unitFiltration _ _ _ _ _ hyJ
  exact mul_mem hyJ (relativeUnitFiltration_le_simpleJ _ _ _ _
    ⟨hb.1, (S.chain.unitFiltration 0).mul_mem_cancel_left hyU |>.mp hx⟩)

/-- The first `J` group is the intersection of `J` and the first order-unit congruence group. -/
theorem simpleJOne_eq_unit_inf (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple)
    (q : S.DefiningSequenceChoice) : J₁[S,q] = J[S,q] ⊓ S.chain.unitFiltration 1 := by
  refine le_antisymm (le_inf (simpleJGroup_one_le_simpleJ _ _ _ _)
    (simpleJGroup_le_unitFiltration _ _ _ _ _)) ?_
  have hg := (simpleStratumGroupProperties F V S hr hs q).1
  rintro g ⟨hgJ, hgU⟩
  change g ∈ (J[S,q] : Set G) at hgJ
  rw [(hg 0).2] at hgJ
  change g ∈ (J₁[S,q] : Set G)
  rw [(hg 1).2]
  exact ⟨hgU, hgJ.2⟩

/-- Conjugation of the character pair by an order unit transports the `J` group. -/
theorem simpleJ_eq_conjugate_of_characterPair_eq
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S T : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hr : S.r = 0) (hr' : T.r = 0) (hs : S.IsSimple) (ht : T.IsSimple)
    (ho : S.chain.order = T.chain.order)
    {θ : H[S,q] →* ℂˣ} {θ' : H[T,q'] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q])
    (hθ' : θ' ∈ C[ψF,T,q']) (u : S.chain.unitFiltration 0)
    (hp : (⟨_, θ'⟩ : CharacterPair G) = CharacterPair.conj (u : G) ⟨_, θ⟩) :
    J[T,q'] = conjugateSubgroup (u : G)⁻¹ J[S,q] := by
  have hN : characterNormalizerSubgroup θ' =
      characterNormalizerSubgroup (θ.comp (conjSubgroupEquiv (u : G)⁻¹ H[S,q]).symm.toMonoidHom) :=
    congrArg (fun P : CharacterPair G => characterNormalizerSubgroup P.2) hp
  let φ : G ≃* G := MulAut.conj (u : G)⁻¹
  have hH (x : G) : φ x ∈ conjugateSubgroup (u : G)⁻¹ H[S,q] ↔ x ∈ H[S,q] := by
    rw [mem_conjugateSubgroup_iff]
    change ((u : G)⁻¹)⁻¹ * ((u : G)⁻¹ * x * ((u : G)⁻¹)⁻¹) * (u : G)⁻¹ ∈ H[S,q] ↔ _
    simp [mul_assoc]
  have hC : CharacterCorresponds φ θ
      (θ.comp (conjSubgroupEquiv (u : G)⁻¹ H[S,q]).symm.toMonoidHom) := by
    intro x hx hx'
    change θ ((conjSubgroupEquiv (u : G)⁻¹ H[S,q]).symm ⟨φ x, hx'⟩) = θ ⟨x, hx⟩
    rw [show (⟨φ x, hx'⟩ : conjugateSubgroup (u : G)⁻¹ H[S,q]) =
      conjSubgroupEquiv (u : G)⁻¹ H[S,q] ⟨x, hx⟩ from rfl, MulEquiv.symm_apply_apply]
  rw [simpleJ_eq_unit_inf_characterNormalizer ψF hψ S hr hs q hθ,
    simpleJ_eq_unit_inf_characterNormalizer ψF hψ T hr' ht q' hθ',
    ← LatticeChain.unitFiltration_eq_of_order_eq ho, hN]
  ext x
  obtain ⟨y, rfl⟩ := φ.surjective x
  rw [mem_conjugateSubgroup_iff]
  have hy : ((u : G)⁻¹)⁻¹ * φ y * (u : G)⁻¹ = y := by
    change ((u : G)⁻¹)⁻¹ * ((u : G)⁻¹ * y * ((u : G)⁻¹)⁻¹) * (u : G)⁻¹ = y
    group
  rw [hy, Subgroup.mem_inf, Subgroup.mem_inf]
  exact and_congr (by change (u : G)⁻¹ * y * ((u : G)⁻¹)⁻¹ ∈ S.chain.unitFiltration 0 ↔ _
                      rw [Subgroup.mul_mem_cancel_right _ (inv_mem (inv_mem u.property)),
                        Subgroup.mul_mem_cancel_left _ (inv_mem u.property)])
    (mem_characterNormalizer_iff φ hH hC y)

/-- Equal characters on the same order have the same two `J` groups. -/
theorem simpleJ_eq_of_characterPair_eq
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S T : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hr : S.r = 0) (hr' : T.r = 0) (hs : S.IsSimple) (ht : T.IsSimple)
    (ho : S.chain.order = T.chain.order)
    {θ : H[S,q] →* ℂˣ} {θ' : H[T,q'] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q])
    (hθ' : θ' ∈ C[ψF,T,q']) (hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩) :
    J[S,q] = J[T,q'] ∧ J₁[S,q] = J₁[T,q'] := by
  have hN := congrArg (fun P : CharacterPair G => characterNormalizerSubgroup P.2) hp
  have hJ : J[S,q] = J[T,q'] := by
    rw [simpleJ_eq_unit_inf_characterNormalizer ψF hψ S hr hs q hθ,
      simpleJ_eq_unit_inf_characterNormalizer ψF hψ T hr' ht q' hθ',
      hN, LatticeChain.unitFiltration_eq_of_order_eq ho]
  refine ⟨hJ, ?_⟩
  rw [simpleJOne_eq_unit_inf S hr hs q, simpleJOne_eq_unit_inf T hr' ht q',
    hJ, LatticeChain.unitFiltration_eq_of_order_eq ho]

end Langlands.BushnellKutzko
