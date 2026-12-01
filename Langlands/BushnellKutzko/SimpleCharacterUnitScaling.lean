import Langlands.BushnellKutzko.DefiningSequenceUnitScaling
import Langlands.BushnellKutzko.IntertwiningCentralizerComparison

/-! # Absorbing a unit change of additive character -/

noncomputable section

namespace Langlands.BushnellKutzko

universe uO uF uV

variable {O : Type uO} {F : Type uF} {V : Type uV} [CommRing O] [Field F] [Algebra O F]
  [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "Chain" => LatticeChain O F V

private theorem finiteCriticalDepth_unit_smul (a : Oˣ) (L : Chain) (n : ℤ) (β : A) :
    finiteCriticalDepth L n ((a : O) • β) = finiteCriticalDepth L n β := by
  simp only [finiteCriticalDepth, simpleCriticalDepth, criticalExponent_unit_smul]

private theorem simpleStratumLattices_unit_smul (a : Oˣ) (L : Chain) (n : ℤ) (β : A)
    (tail : List A) : simpleStratumLattices L n ((a : O) • β) (tail.map ((a : O) • ·)) =
      simpleStratumLattices L n β tail := by
  induction tail generalizing β with
  | nil => simp only [List.map_nil, simpleStratumLattices, centralizerLattice_unit_smul]
  | cons γ tail ih =>
    simp only [List.map_cons, simpleStratumLattices, centralizerLattice_unit_smul,
      finiteCriticalDepth_unit_smul, ih]

theorem simpleHGroup_unit_smul (a : Oˣ) (L : Chain) (n : ℤ) (β : A) (tail : List A) (m : ℕ) :
    simpleHGroup L n ((a : O) • β) (tail.map ((a : O) • ·)) m = simpleHGroup L n β tail m := by
  simp only [simpleHGroup, simpleHCarrier, simpleHLattice, simpleStratumLattices_unit_smul]

theorem simpleJGroup_unit_smul (a : Oˣ) (L : Chain) (n : ℤ) (β : A) (tail : List A) (m : ℕ) :
    simpleJGroup L n ((a : O) • β) (tail.map ((a : O) • ·)) m = simpleJGroup L n β tail m := by
  simp only [simpleJGroup, simpleJCarrier, simpleJLattice, simpleStratumLattices_unit_smul]

theorem centralizerUnitGroup_unit_smul (a : Oˣ) (β : A) :
    centralizerUnitGroup ((a : O) • β) = centralizerUnitGroup β := by
  ext g
  change ((a : O) • β) * (g : A) = (g : A) * ((a : O) • β) ↔ β * (g : A) = (g : A) * β
  rw [smul_mul_assoc, mul_smul_comm, a.isUnit.smul_left_cancel]

theorem relativeUnitFiltration_unit_smul (a : Oˣ) (L : Chain) (β : A) (m : ℕ) :
    relativeUnitFiltration L ((a : O) • β) m = relativeUnitFiltration L β m := by
  simp only [relativeUnitFiltration, centralizerUnitGroup_unit_smul]

private theorem relativeOrderNormalizer_unit_smul (a : Oˣ) (L : Chain) (β : A) :
    relativeOrderNormalizer L ((a : O) • β) = relativeOrderNormalizer L β := by
  simp only [relativeOrderNormalizer, centralizerUnitGroup_unit_smul]

private theorem factorsThroughCentralizerDet_unit_smul (a : Oˣ) (β : A)
    {H : Subgroup G} (θ : H →* ℂˣ) :
    factorsThroughCentralizerDet ((a : O) • β) θ ↔ factorsThroughCentralizerDet β θ := by
  let D (E : Subalgebra F A) := ∃ hE : IsField E,
    let := hE.toField
    let ι := relativeEndUnits (F := F) (V := V) E
    let U := H.comap ι
    let d := (Units.map (LinearMap.det : Module.End E V →* E)).comp U.subtype
    ∃ η : d.range →* ℂˣ, ∀ x : U, θ ⟨ι x, x.property⟩ = η (d.rangeRestrict x)
  change D (elementAlgebra ((a : O) • β)) ↔ D (elementAlgebra β)
  rw [elementAlgebra_unit_smul]

private theorem elementCharacter_unit_smul (a : Oˣ) {ψ χ : AddChar F ℂ}
    (hψ : ∀ x : F, χ x = ψ (algebraMap O F (a : O) * x)) (β : A) :
    elementCharacter (traceCharacter ψ) ((a : O) • β) = elementCharacter (traceCharacter χ) β := by
  funext g
  rw [elementCharacter_apply, elementCharacter_apply, traceCharacter_apply, traceCharacter_apply,
    hψ, smul_mul_assoc, ← algebraMap_smul F (a : O), map_smul, smul_eq_mul]

omit [CommRing O] [Algebra O F] [Module O V] [IsScalarTower O F V] in
private theorem characterAgreesOn_of_equal_pairs {H H' K K' P : Subgroup G}
    {θ : H →* ℂˣ} {θ' : H' →* ℂˣ} {χ : K →* ℂˣ} {χ' : K' →* ℂˣ} {twist : G → ℂ}
    (h : (⟨H, θ⟩ : CharacterPair G) = ⟨H', θ'⟩)
    (h' : (⟨K, χ⟩ : CharacterPair G) = ⟨K', χ'⟩) (ha : characterAgreesOn P θ χ twist) :
    characterAgreesOn P θ' χ' twist := by
  obtain ⟨rfl, hθ⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, hχ⟩ := Sigma.mk.inj_iff.mp h'
  cases hθ
  cases hχ
  exact ha

set_option maxHeartbeats 900000 in
/-- Scaling the stratum element and the tail absorbs a unit change of additive character.
The resulting character has the same domain and values as the original character. -/
theorem exists_simpleCharacter_unit_smul (a : Oˣ) {ψ χ : AddChar F ℂ}
    (hψ : ∀ x : F, χ x = ψ (algebraMap O F (a : O) * x))
    (L : Chain) (n : ℤ) (β : A) (tail : List A) (m : ℕ)
    {θ : simpleHGroup L n β tail (m + 1) →* ℂˣ} (hθ : θ ∈ simpleCharacters χ L n β tail m) :
    ∃ θ' ∈ simpleCharacters ψ L n ((a : O) • β) (tail.map ((a : O) • ·)) m,
      (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩ := by
  induction tail generalizing β m with
  | nil =>
    let hH := simpleHGroup_unit_smul a L n β [] (m + 1)
    let θ' := θ.comp (Subgroup.inclusion hH.le)
    have hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩ :=
      CentralizerResidue.pair_eq_of_apply hH.symm fun _ _ _ => rfl
    refine ⟨θ', ?_, hp⟩
    simp only [simpleCharacters, Set.mem_ofPred_eq] at hθ ⊢
    refine ⟨fun g hg => ?_, ?_⟩
    · rw [elementCharacter_unit_smul a hψ]
      exact hθ.1 ⟨g, hH.le g.2⟩ hg
    · rw [factorsThroughCentralizerDet_unit_smul]
      exact (congrArg (fun P : CharacterPair G => factorsThroughCentralizerDet β P.2) hp) ▸ hθ.2
  | cons γ tail ih =>
    let hH := simpleHGroup_unit_smul a L n β (γ :: tail) (m + 1)
    let θ' := θ.comp (Subgroup.inclusion hH.le)
    have hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩ :=
      CentralizerResidue.pair_eq_of_apply hH.symm fun _ _ _ => rfl
    refine ⟨θ', ?_, hp⟩
    change θ' ∈ simpleCharacters ψ L n ((a : O) • β) ((a : O) • γ :: tail.map ((a : O) • ·)) m
    have hD := finiteCriticalDepth_unit_smul a L n β
    by_cases hm : (m : ℤ) < finiteCriticalDepth L n β
    · have hm' := hD.symm ▸ hm
      simp only [simpleCharacters, ite_eq_left hm, Set.mem_ofPred_eq] at hθ
      simp only [simpleCharacters, ite_eq_left hm']
      obtain ⟨hdet, hnorm, θ₀, hθ₀, hagree⟩ := hθ
      obtain ⟨θ₀', hθ₀', hp₀⟩ := ih γ _ hθ₀
      refine ⟨?_, ?_, ?_⟩
      · rw [factorsThroughCentralizerDet_unit_smul]
        exact (congrArg (fun P : CharacterPair G => factorsThroughCentralizerDet β P.2) hp) ▸ hdet
      · rw [relativeOrderNormalizer_unit_smul,
          ← congrArg (fun P : CharacterPair G => characterNormalizer P.2) hp]
        exact hnorm
      · let P (j : ℕ) := ∃ θ₀ ∈ simpleCharacters ψ L n ((a : O) • γ) (tail.map ((a : O) • ·)) j,
          characterAgreesOn
            (simpleHGroup L n ((a : O) • β) ((γ :: tail).map ((a : O) • ·)) (j + 1)) θ' θ₀
            (elementCharacter (traceCharacter ψ) ((a : O) • β - (a : O) • γ))
        change P (max m (finiteCriticalDepth L n ((a : O) • β) / 2).toNat)
        rw [hD]
        refine ⟨θ₀', hθ₀', ?_⟩
        rw [← smul_sub, elementCharacter_unit_smul a hψ]
        let j := max m (finiteCriticalDepth L n β / 2).toNat
        let twist := elementCharacter (traceCharacter χ) (β - γ)
        have he := congrArg (fun P : Subgroup G => characterAgreesOn P θ' θ₀' twist)
          (simpleHGroup_unit_smul a L n β (γ :: tail) (j + 1))
        exact he.mpr (characterAgreesOn_of_equal_pairs hp hp₀ hagree)
    · have hm' := hD.symm ▸ hm
      simp only [simpleCharacters, ite_eq_right hm, Set.mem_ofPred_eq] at hθ
      simp only [simpleCharacters, ite_eq_right hm']
      obtain ⟨θ₀, hθ₀, hdom, hagree⟩ := hθ
      obtain ⟨θ₀', hθ₀', hp₀⟩ := ih γ _ hθ₀
      refine ⟨θ₀', hθ₀', ?_, ?_⟩
      · rw [← List.map_cons, simpleHGroup_unit_smul, simpleHGroup_unit_smul, hdom]
      · have he := congrArg (fun P : Subgroup G => characterAgreesOn P θ' θ₀' (fun _ => 1)) hH
        exact he.mpr (characterAgreesOn_of_equal_pairs hp hp₀ hagree)

end Langlands.BushnellKutzko
