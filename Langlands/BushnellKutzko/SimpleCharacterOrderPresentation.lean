import Langlands.BushnellKutzko.SimpleCharacterInvariantsProof

/-! # Independence of the chain presentation of a simple character pair -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "Chain" => LatticeChain 𝒪[F] F V

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem simpleStratumLattices_order_congr {L M : Chain}
    (hP : L.endFiltration = M.endFiltration) (n : ℤ) (b : A) (tail : List A) :
    simpleStratumLattices L n b tail = simpleStratumLattices M n b tail := by
  induction tail generalizing b with
  | nil => simp only [simpleStratumLattices, StratumEquivalence.centralizerLattice_congr hP, hP]
  | cons a tail ih =>
    simp only [simpleStratumLattices, StratumEquivalence.centralizerLattice_congr hP, hP, ih,
      finiteCriticalDepth, simpleCriticalDepth, StratumEquivalence.criticalExponent_congr hP]

private theorem simpleHGroup_order_congr {L M : Chain} (h : L.order = M.order)
    (n : ℤ) (b : A) (tail : List A) (k : ℕ) :
    simpleHGroup L n b tail k = simpleHGroup M n b tail k := by
  simp only [simpleHGroup, simpleHCarrier, simpleHLattice, LatticeChain.unitFiltration_eq_of_order_eq h,
    simpleStratumLattices_order_congr (LatticeChain.endFiltration_eq_of_order_eq h)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem characterAgreesOn_of_pair_eq {H H' K K' P : Subgroup G}
    {θ : H →* ℂˣ} {θ' : H' →* ℂˣ} {χ : K →* ℂˣ} {χ' : K' →* ℂˣ} {twist : G → ℂ}
    (h : (⟨H, θ⟩ : CharacterPair G) = ⟨H', θ'⟩)
    (h' : (⟨K, χ⟩ : CharacterPair G) = ⟨K', χ'⟩) (ha : characterAgreesOn P θ χ twist) :
    characterAgreesOn P θ' χ' twist := by
  obtain ⟨rfl, hθ⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, hχ⟩ := Sigma.mk.inj_iff.mp h'
  cases hθ
  cases hχ
  exact ha

/-- Changing the chain while keeping the hereditary order preserves the simple character as
an actual subgroup–character pair. -/
theorem exists_simpleCharacter_of_order_eq (ψF : AddChar F ℂ) {L M : Chain}
    (ho : L.order = M.order) (n : ℤ) (β : A) (tail : List A) (m : ℕ)
    {θ : simpleHGroup L n β tail (m + 1) →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψF L n β tail m) :
    ∃ θ' ∈ simpleCharacters ψF M n β tail m,
      (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩ := by
  have hH := simpleHGroup_order_congr ho n
  have hU := LatticeChain.unitFiltration_eq_of_order_eq ho
  have hD (b : A) : finiteCriticalDepth L n b = finiteCriticalDepth M n b := by
    simp only [finiteCriticalDepth, simpleCriticalDepth, LatticeChain.criticalExponent_eq_of_order_eq ho]
  have hN (b : A) : relativeOrderNormalizer L b = relativeOrderNormalizer M b := by
    rw [relativeOrderNormalizer, relativeOrderNormalizer, LatticeChain.stabilizer_eq_of_order_eq ho]
  induction tail generalizing β m with
  | nil =>
    let θ' := θ.comp (Subgroup.inclusion (hH β [] (m + 1)).symm.le)
    have hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩ :=
      CentralizerResidue.pair_eq_of_apply (hH β [] (m + 1)) fun _ _ _ => rfl
    refine ⟨θ', ?_, hp⟩
    simp only [simpleCharacters, Set.mem_ofPred_eq] at hθ ⊢
    refine ⟨fun g hg => ?_, ?_⟩
    · rw [← hU] at hg
      exact hθ.1 ⟨g, (hH β [] (m + 1)).symm.le g.2⟩ hg
    · exact (congrArg (fun P : CharacterPair G => factorsThroughCentralizerDet β P.2) hp) ▸ hθ.2
  | cons γ tail ih =>
    let θ' := θ.comp (Subgroup.inclusion (hH β (γ :: tail) (m + 1)).symm.le)
    have hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩ :=
      CentralizerResidue.pair_eq_of_apply (hH β (γ :: tail) (m + 1)) fun _ _ _ => rfl
    refine ⟨θ', ?_, hp⟩
    by_cases hm : (m : ℤ) < finiteCriticalDepth M n β
    · have hmL := (hD β).symm ▸ hm
      simp only [simpleCharacters, ite_eq_left hmL, Set.mem_ofPred_eq] at hθ
      simp only [simpleCharacters, ite_eq_left hm, Set.mem_ofPred_eq]
      rw [hD] at hθ
      obtain ⟨hdet, hnorm, χ, hχ, hagree⟩ := hθ
      obtain ⟨χ', hχ', hpχ⟩ := ih γ _ hχ
      refine ⟨(congrArg (fun P : CharacterPair G => factorsThroughCentralizerDet β P.2) hp) ▸ hdet,
        ?_, χ', hχ', ?_⟩
      · rwa [← hN, ← congrArg (fun P : CharacterPair G => characterNormalizer P.2) hp]
      · rw [← hH]
        exact characterAgreesOn_of_pair_eq hp hpχ hagree
    · have hmL := (hD β).symm ▸ hm
      simp only [simpleCharacters, ite_eq_right hmL, Set.mem_ofPred_eq] at hθ
      simp only [simpleCharacters, ite_eq_right hm, Set.mem_ofPred_eq]
      obtain ⟨χ, hχ, hdom, hagree⟩ := hθ
      obtain ⟨χ', hχ', hpχ⟩ := ih γ _ hχ
      refine ⟨χ', hχ', ?_, ?_⟩
      · rw [← hH, ← hH, hdom]
      · have he := congrArg (fun P : Subgroup G => characterAgreesOn P θ' χ' (fun _ => 1))
          (hH β (γ :: tail) (m + 1))
        exact he.mp (characterAgreesOn_of_pair_eq hp hpχ hagree)

end Langlands.BushnellKutzko
