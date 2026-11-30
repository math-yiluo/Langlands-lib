import Langlands.BushnellKutzko.SimpleTypesOverCharacterGroups

/-! # Heisenberg representations and β-extensions over a common simple character -/

noncomputable section

open ValuativeRel Langlands.Group.RelativeWeyl
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW uW'

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] {W' : Type uW'} [AddCommGroup W'] [Module ℂ W']

local notation "G" => (Module.End F V)ˣ
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "J[" S "," q "]" => simpleJ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" S "," q "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q) 0

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conjEquivOfEq_one_symm_val {K K' : Subgroup G}
    (h : K' = conjugateSubgroup 1 K) (k : K') :
    ((conjEquivOfEq 1 h).symm k : G) = k := by
  rw [coe_conjEquivOfEq_symm, inv_one, one_mul, mul_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem selfIntertwining_comp_identity_conj {K K' : Subgroup G}
    (h : K' = conjugateSubgroup 1 K) (ρ : Representation ℂ K W) :
    representationSelfIntertwining (ρ.comp (conjEquivOfEq 1 h).symm.toMonoidHom) =
      representationSelfIntertwining ρ := by
  ext x
  exact selfIntertwines_comp_mulEquiv_iff (MonoidHom.id G) Function.injective_id
    (conjEquivOfEq 1 h).symm (conjEquivOfEq_one_symm_val h) ρ x

/-- Transport of a Heisenberg representation and its β-extension between presentations of a
common simple character. The intertwining formula in BK93 (5.1.1) gives the equality of the
two centralizer double coset sets. -/
theorem extensions_of_characterPair_eq
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S T : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hr : S.r = 0) (hr' : T.r = 0) (hs : S.IsSimple) (ht : T.IsSimple)
    {θ : H[S,q] →* ℂˣ} {θ' : H[T,q'] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q])
    (hθ' : θ' ∈ C[ψF,T,q']) (hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩)
    (hJ : J[T,q'] = conjugateSubgroup 1 J[S,q]) (hJ₁ : J₁[T,q'] = conjugateSubgroup 1 J₁[S,q])
    {η : Representation ℂ J₁[S,q] W} {κ : Representation ℂ J[S,q] W'}
    (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η)
    (hκ : IsBetaExtension S.chain S.n S.b q.tail η κ) :
    let η' := η.comp (conjEquivOfEq 1 hJ₁).symm.toMonoidHom
    let κ' := κ.comp (conjEquivOfEq 1 hJ).symm.toMonoidHom
    IsHeisenbergRepresentation T.chain T.n T.b q'.tail θ' η' ∧
      IsBetaExtension T.chain T.n T.b q'.tail η' κ' := by
  dsimp only
  have hH : H[T,q'] = conjugateSubgroup 1 H[S,q] := by
    rw [conjugateSubgroup_one]
    exact (congrArg Sigma.fst hp).symm
  have hpair : (⟨_, θ⟩ : CharacterPair G) =
      ⟨_, θ.comp (conjEquivOfEq 1 hH).symm.toMonoidHom⟩ := by
    apply CentralizerResidue.pair_eq_of_apply (congrArg Sigma.fst hp)
    intro x hx hx'
    exact congrArg θ (Subtype.ext (conjEquivOfEq_one_symm_val hH ⟨x, hx'⟩).symm)
  have hchar : θ.comp (conjEquivOfEq 1 hH).symm.toMonoidHom = θ' :=
    eq_of_heq (Sigma.mk.inj_iff.mp (hpair.symm.trans hp)).2
  have hη' := hη.conj 1 hH hJ₁
  rw [hchar] at hη'
  refine ⟨hη', ?_⟩
  obtain ⟨hfin, hsm, ⟨e⟩, hint⟩ := hκ
  refine ⟨hfin, hsm.conj 1 hJ, ⟨?_⟩, ?_⟩
  · refine equivOfPullback e (conjEquivOfEq 1 hJ₁).symm.toMonoidHom (fun x => ?_) (fun _ => rfl)
    apply congrArg κ
    exact conjEquivOfEq_symm_inclusion 1 hJ₁ hJ _ _ x
  · intro y hy
    rw [selfIntertwining_comp_identity_conj hJ]
    have hy' : y ∈ representationSelfIntertwining
        (η.comp (conjEquivOfEq 1 hJ₁).symm.toMonoidHom) := by
      rw [((heisenbergRepresentation.{uF, uV, uW, 0, 0} F V ψF hψ T hr' ht q' θ' hθ').2.2 _ _ hη').2.2]
      exact ⟨y, ⟨1, one_mem _, y, hy, one_mul y⟩, 1, one_mem _, mul_one y⟩
    rw [selfIntertwining_comp_identity_conj hJ₁,
      ((heisenbergRepresentation.{uF, uV, uW, 0, 0} F V ψF hψ S hr hs q θ hθ).2.2 _ _ hη).2.2] at hy'
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩ := hy'
    exact (intertwines_mul_left_right_iff κ b
      ⟨a, simpleJGroup_one_le_simpleJ _ _ _ _ ha⟩
      ⟨c, simpleJGroup_one_le_simpleJ _ _ _ _ hc⟩).2 (hint b hb)

end Langlands.BushnellKutzko
