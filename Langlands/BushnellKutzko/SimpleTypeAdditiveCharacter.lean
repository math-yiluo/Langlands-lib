import Langlands.BushnellKutzko.AdditiveCharacterUnitComparison
import Langlands.BushnellKutzko.SimpleCharacterUnitScaling
import Langlands.BushnellKutzko.SimpleTypesOverCharacter

/-! # A common base additive character for simple types -/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BushnellKutzko

universe uF uV uW

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "Chain" => LatticeChain 𝒪[F] F V
local notation "S₀" => Stratum 𝒪[F] F V
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "J[" S "," q "," m "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) m
local notation "U[" S "]" => relativeUnitFiltration (Stratum.chain S) (Stratum.b S) 0

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem Stratum.scale_simpleJGroup (S : S₀) (q : S.DefiningSequenceChoice) (a : 𝒪[F]ˣ)
    (m : ℕ) : J[S.scale a,q.scale a,m] = J[S,q,m] := by
  change simpleJGroup S.chain S.n ((a : 𝒪[F]) • S.b) (q.scale a).tail m = _
  rw [Stratum.DefiningSequenceChoice.tail_scale, simpleJGroup_unit_smul]

-- Expose the field, groups, and inclusions on which the type data depend.
private def kindADataAfterCharacter (L : Chain) (E : Subalgebra F A) (hE : IsField E)
    (hnorm : let := hE.toField; ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
    (H J₁ J₀ U C : Subgroup G) (hH : H ≤ J₁) (hJ : J₁ ≤ J₀) (hU : U ≤ J₀)
    (hu : U ≤ L.unitFiltration 0) (e : ℕ) (θ : H →* ℂˣ)
    {J : Subgroup G} (ρ : Representation ℂ J W) : Prop :=
  let := hE.toField
  have : FiniteDimensional F E := L.finiteDimensional_subfield E
  let := subfieldIntegers_isDiscreteValuationRing F E
  let LE := L.subfieldChain E hnorm
  let k := ResidueField (subfieldIntegers F E)
  e = LE.period ∧
  ∃ (dη : ℕ) (η : Representation ℂ J₁ (Fin dη → ℂ)),
    (FiniteDimensional ℂ (Fin dη → ℂ) ∧ IsSmoothRepresentation η ∧ η.IsIrreducible ∧
      ∃ f : Representation.IntertwiningMap (characterRepresentation θ)
        (η.comp (Subgroup.inclusion hH)), f ≠ 0) ∧
  ∃ (dκ : ℕ) (κ : Representation ℂ J₀ (Fin dκ → ℂ)),
    (FiniteDimensional ℂ (Fin dκ → ℂ) ∧ IsSmoothRepresentation κ ∧
      Nonempty (Representation.Equiv (κ.comp (Subgroup.inclusion hJ)) η) ∧
      ∀ y ∈ C, y ∈ representationSelfIntertwining κ) ∧
  ∃ (f d : ℕ) (σ₀ : Representation ℂ (GeneralLinear f k) (Fin d → ℂ)),
    σ₀.IsIrreducible ∧ FiniteGeneralLinear.IsCuspidal σ₀ ∧
  ∃ (b : ∀ i : Fin e, Module.Basis (Fin f) k (LE.Layer ((i : ℕ) : ℤ)))
    (φ : U →* (Fin e → GeneralLinear f k)),
    IsLayerReduction LE U (fun _ hx i _ hv => L.apply_mem_lattice_of_mem_unitFiltration
      (hu hx) i hv) b φ ∧
  ∃ (dσ : ℕ) (σ : Representation ℂ J₀ (Fin dσ → ℂ)),
    IsSmoothRepresentation σ ∧
    (∀ j : J₀, (j : G) ∈ J₁ → σ j = 1) ∧
    Nonempty (Representation.Equiv (σ.comp (Subgroup.inclusion hU))
      ((tensorPowerRepresentation σ₀ e).comp φ)) ∧
    IsPairIsomorphic ρ (κ.tprod σ)

private theorem kindADataAfterCharacter_congr {L : Chain} {E E' : Subalgebra F A}
    {hE : IsField E} {hE' : IsField E'}
    {hnorm : let := hE.toField; ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer}
    {hnorm' : let := hE'.toField; ∀ a : E'ˣ, subfieldUnits F E' V a ∈ L.stabilizer}
    {H H' J₁ J₁' J₀ J₀' U U' C C' : Subgroup G}
    {hH : H ≤ J₁} {hH' : H' ≤ J₁'} {hJ : J₁ ≤ J₀} {hJ' : J₁' ≤ J₀'}
    {hU : U ≤ J₀} {hU' : U' ≤ J₀'} {hu : U ≤ L.unitFiltration 0} {hu' : U' ≤ L.unitFiltration 0}
    {e : ℕ} {θ : H →* ℂˣ} {θ' : H' →* ℂˣ}
    {J : Subgroup G} {ρ : Representation ℂ J W}
    (heq : E = E') (h₁ : J₁ = J₁') (h₀ : J₀ = J₀') (hUeq : U = U') (hC : C = C')
    (hp : (⟨H, θ⟩ : CharacterPair G) = ⟨H', θ'⟩)
    (h : kindADataAfterCharacter L E hE hnorm H J₁ J₀ U C hH hJ hU hu e θ ρ) :
    kindADataAfterCharacter L E' hE' hnorm' H' J₁' J₀' U' C' hH' hJ' hU' hu' e θ' ρ := by
  subst E' J₁' J₀' U' C'
  obtain ⟨rfl, hθ⟩ := Sigma.mk.inj_iff.mp hp
  cases hθ
  exact h

set_option maxHeartbeats 2400000 in
private theorem isSimpleTypeDataOver_unit_smul {ψ χ : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψ) (a : 𝒪[F]ˣ)
    (hχ : ∀ x : F, χ x = ψ (((a : 𝒪[F]) : F) * x))
    (S : S₀) (q : S.DefiningSequenceChoice) {e : ℕ} {θ : H[S,q] →* ℂˣ}
    {J : Subgroup G} {ρ : Representation ℂ J W}
    (h : IsSimpleTypeDataOver χ S q e θ ρ) :
    ∃ θ', IsSimpleTypeDataOver ψ (S.scale a) (q.scale a) e θ' ρ := by
  obtain ⟨_, hr, hP, hS, he, hθ, hdata⟩ := h
  let T := S.scale a
  let q' := q.scale a
  have hchar : ∃ θ' ∈ simpleCharacters ψ T.chain T.n T.b q'.tail 0,
      (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩ := by
    change ∃ θ' ∈ simpleCharacters ψ S.chain S.n ((a : 𝒪[F]) • S.b) (q.scale a).tail 0,
      (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩
    rw [Stratum.DefiningSequenceChoice.tail_scale]
    exact exists_simpleCharacter_unit_smul a hχ S.chain S.n S.b q.tail 0 hθ
  obtain ⟨θ', hθ', hp⟩ := hchar
  have hT : T.IsSimple := hS.scale a
  have hd : kindADataAfterCharacter S.chain (elementAlgebra S.b) hS.1.1.fst hS.1.1.snd
      H[S,q] J[S,q,1] J[S,q,0] U[S] (centralizerUnitGroup S.b)
      (simpleHGroup_le_simpleJGroup _ _ _ _ _) (simpleJGroup_one_le_simpleJ _ _ _ _)
      (relativeUnitFiltration_le_simpleJ _ _ _ _) inf_le_right e θ ρ := ⟨he, hdata⟩
  have heq : elementAlgebra S.b = elementAlgebra T.b := (elementAlgebra_unit_smul a S.b).symm
  have hU : U[S] = U[T] := (relativeUnitFiltration_unit_smul a S.chain S.b 0).symm
  have hC : centralizerUnitGroup S.b = centralizerUnitGroup T.b :=
    (centralizerUnitGroup_unit_smul a S.b).symm
  have hd' : kindADataAfterCharacter S.chain (elementAlgebra T.b) hT.1.1.fst hT.1.1.snd
      H[T,q'] J[T,q',1] J[T,q',0] U[T] (centralizerUnitGroup T.b)
      (simpleHGroup_le_simpleJGroup _ _ _ _ _) (simpleJGroup_one_le_simpleJ _ _ _ _)
      (relativeUnitFiltration_le_simpleJ _ _ _ _) inf_le_right e θ' ρ :=
    kindADataAfterCharacter_congr heq (S.scale_simpleJGroup q a 1).symm
      (S.scale_simpleJGroup q a 0).symm hU hC hp hd
  obtain ⟨he', hdata'⟩ := hd'
  exact ⟨θ', hψ, hr, hP, hT, he', hθ', hdata'⟩

/-- Kind (a) data can be exhibited on the same chain and at the same levels using any
additive character of the prescribed conductor. -/
theorem exists_isSimpleTypeDataOver_of_additiveCharacter {ψ χ : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψ) (S : S₀) (q : S.DefiningSequenceChoice) {e : ℕ}
    {J : Subgroup G} {ρ : Representation ℂ J W} (h : IsSimpleTypeData χ S q e ρ) :
    ∃ (T : S₀) (q' : T.DefiningSequenceChoice) (θ' : H[T,q'] →* ℂˣ),
      T.chain = S.chain ∧ T.n = S.n ∧ IsSimpleTypeDataOver ψ T q' e θ' ρ := by
  obtain ⟨a, ha⟩ := exists_integerUnit_mul_of_isBKAdditiveCharacter hψ h.1
  obtain ⟨θ, hθ⟩ := (isSimpleTypeData_iff_exists_isSimpleTypeDataOver χ S q e ρ).mp h
  obtain ⟨θ', hθ'⟩ := isSimpleTypeDataOver_unit_smul hψ a ha S q hθ
  exact ⟨S.scale a, q.scale a, θ', rfl, rfl, hθ'⟩

end Langlands.BushnellKutzko
