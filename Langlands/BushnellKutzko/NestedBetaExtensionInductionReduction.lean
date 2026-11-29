import Langlands.BushnellKutzko.NestedBetaExtensionInductionStatement
import Langlands.BushnellKutzko.NestedHeisenbergDegreeStatement
import Langlands.BushnellKutzko.NestedBetaExtensionGroups
import Langlands.BushnellKutzko.BetaExtensionCoinductionTransfer
import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof
import Langlands.BushnellKutzko.BetaExtensionTwist.Multiplicity
import Langlands.BushnellKutzko.BetaExtensionTwist.HeisenbergTrace
import Langlands.BushnellKutzko.RelativeUnitDoubleCosetProof
import Langlands.BushnellKutzko.NestedCharacterTriviality

/-!
# Transporting a `β`-extension along nested orders: the reduction
-/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

open Representation Langlands.Clifford

universe uF uV uW uW₁ uW₂ uX

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ

/-- The facts of BK93 (5.1.1) about a representation lying over a simple character, in the form
used below: scalars on `H¹`, the degree, the intertwining, and the vanishing of the trace off
`H¹`. -/
theorem heisenberg_facts {W : Type uW} [AddCommGroup W] [Module ℂ W] {ψF : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψF) (S : Stratum 𝒪[F] F V) (h0 : S.r = 0) (hS : S.IsSimple)
    (q : S.DefiningSequenceChoice) {θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail 0)
    {η : Representation ℂ (simpleJGroup S.chain S.n S.b q.tail 1) W}
    (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η) :
    (∀ h : simpleHGroup S.chain S.n S.b q.tail 1,
      η (Subgroup.inclusion (simpleHGroup_le_simpleJGroup S.chain S.n S.b q.tail 1) h) =
        ((θ h : ℂˣ) : ℂ) • LinearMap.id) ∧
    ((simpleHGroup S.chain S.n S.b q.tail 1).subgroupOf
      (simpleJGroup S.chain S.n S.b q.tail 1)).FiniteIndex ∧
    (∀ x : G, Intertwines η η x → ∃ j ∈ simpleJGroup S.chain S.n S.b q.tail 1,
      ∃ b ∈ centralizerUnitGroup S.b, ∃ j' ∈ simpleJGroup S.chain S.n S.b q.tail 1,
        x = j * b * j') ∧
    (∀ b ∈ centralizerUnitGroup S.b, Intertwines η η b) ∧
    (∀ g : simpleJGroup S.chain S.n S.b q.tail 1,
      (g : G) ∉ simpleHGroup S.chain S.n S.b q.tail 1 → η.character g = 0) := by
  let H := simpleHGroup S.chain S.n S.b q.tail 1
  let J := simpleJGroup S.chain S.n S.b q.tail 1
  let hHJ : H ≤ J := simpleHGroup_le_simpleJGroup S.chain S.n S.b q.tail 1
  obtain ⟨hscalar, hdim, hsupport⟩ :=
    (heisenbergRepresentation_of.{uF, uV, uW, uW, uW} simpleCharacterPairing
      simpleCharacterIntertwining simpleStratumGroupProperties F V ψF hψ S h0 hS q θ hθ).2.2 W η hη
  have := hη.1
  have := hη.2.2.1
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ J) η.asModule
  have hd : H.relIndex J ≠ 0 := hdim ▸ pow_ne_zero 2 (Module.finrank_pos (R := ℂ) (M := W)).ne'
  have hnorm : J ≤ Subgroup.normalizer H := (simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail).trans
    (((simpleStratumGroupProperties F V S h0 hS q).2.2.2.1 0).2.2)
  have : (H.subgroupOf J).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  let N := H.subgroupOf J
  let nH : N →* H := (J.subtype.comp N.subtype).codRestrict H fun x => x.property
  refine ⟨hscalar, ⟨hd⟩, fun x hx => ?_, fun b hb => ?_, fun g hg =>
    character_eq_zero_of_scalar_index η N (θ.comp nH) (fun n => hscalar (nH n))
      hdim g hg⟩
  · have hx' : x ∈ ((J : Set G) * (centralizerUnitGroup S.b : Set G)) * (J : Set G) := hsupport ▸ hx
    obtain ⟨ay, hay, c, hc, rfl⟩ := Set.mem_mul.mp hx'
    obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_mul.mp hay
    exact ⟨a, ha, y, hy, c, hc, rfl⟩
  · have hb' : b ∈ ((J : Set G) * (centralizerUnitGroup S.b : Set G)) * (J : Set G) :=
      Set.mem_mul.mpr ⟨b, Set.mem_mul.mpr ⟨1, J.one_mem, b, hb, one_mul b⟩, 1, J.one_mem,
        mul_one b⟩
    change b ∈ representationSelfIntertwining η
    rw [hsupport]
    exact hb'

set_option maxHeartbeats 1000000 in
/-- **BK93 (5.2.5) for nested orders, from the degree formula and the triviality of invariant
characters.** The conclusion of `NestedBetaExtensionInductionStatement` holds for given data
once the degree formula (5.1.17) holds for them (`hdeg`), and once every character of
`U¹(𝔅₂) J¹(β, 𝔄₁)` trivial on `J¹(β, 𝔄₁)` and invariant under conjugation by `B^×` where
defined is trivial (`htriv`). -/
theorem nestedBetaExtensionInduction_of_degree_of_triviality {ψF : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψF) (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b)
    (h0₁ : S₁.r = 0) (h0₂ : S₂.r = 0) (hs₁ : S₁.IsSimple) (hs₂ : S₂.IsSimple)
    (hrefine : ∀ i : ℤ, ∃ j : ℤ, S₂.chain.lattice j = S₁.chain.lattice i)
    (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice)
    (θ₁ : simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1 →* ℂˣ)
    (hθ₁ : θ₁ ∈ simpleCharacters ψF S₁.chain S₁.n S₁.b q₁.tail 0)
    (θ₂ : simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1 →* ℂˣ)
    (hθ₂ : θ₂ ∈ simpleCharacters ψF S₂.chain S₂.n S₂.b q₂.tail 0)
    (hagree : characterAgreesOn (simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1 ⊓
        simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1) θ₁ θ₂ (fun _ => 1))
    {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁]
    (η₁ : Representation ℂ (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W₁)
    (hη₁ : IsHeisenbergRepresentation S₁.chain S₁.n S₁.b q₁.tail θ₁ η₁)
    {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂]
    (η₂ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W₂)
    (hη₂ : IsHeisenbergRepresentation S₂.chain S₂.n S₂.b q₂.tail θ₂ η₂)
    {X : Type uX} [AddCommGroup X] [Module ℂ X]
    (κ₁ : Representation ℂ (simpleJ S₁.chain S₁.n S₁.b q₁.tail) X)
    (hκ₁ : IsBetaExtension S₁.chain S₁.n S₁.b q₁.tail η₁ κ₁)
    (hdeg : Module.finrank ℂ W₁ *
        (relativeUnitFiltration S₂.chain S₁.b 1 ⊔
          simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex (S₂.chain.unitFiltration 1) =
      Module.finrank ℂ W₂ *
        (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex (S₂.chain.unitFiltration 1))
    (htriv : ∀ χ : (relativeUnitFiltration S₂.chain S₁.b 1 ⊔
        simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Subgroup G) →* ℂˣ,
      (∀ x : ↥(relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1),
        (x : G) ∈ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 → χ x = 1) →
      (∀ y ∈ centralizerUnitGroup S₁.b,
        ∀ x : ↥(relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1),
        ∀ hx : y * (x : G) * y⁻¹ ∈
        relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1,
          χ ⟨_, hx⟩ = χ x) → ∀ x, χ x = 1) :
    ∃ κ₂ : Representation ℂ (simpleJ S₂.chain S₂.n S₂.b q₂.tail) W₂,
      κ₂.comp (Subgroup.inclusion (simpleJGroup_one_le_simpleJ S₂.chain S₂.n S₂.b q₂.tail)) =
        η₂ ∧
      ∀ (hPJ : relativeUnitFiltration S₂.chain S₁.b 0 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
          ≤ simpleJ S₁.chain S₁.n S₁.b q₁.tail)
        (hPΓ : relativeUnitFiltration S₂.chain S₁.b 0 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
          ≤ relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1)
        (hJΓ : simpleJ S₂.chain S₂.n S₂.b q₂.tail ≤
          relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1),
        Nonempty (Representation.Equiv
          (Representation.coind ((relativeUnitFiltration S₂.chain S₁.b 0 ⊔
              simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).subgroupOf
            (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1)).subtype
            ((κ₁.comp (Subgroup.inclusion hPJ)).comp
              (Subgroup.subgroupOfEquivOfLe hPΓ).toMonoidHom))
          (Representation.coind ((simpleJ S₂.chain S₂.n S₂.b q₂.tail).subgroupOf
            (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1)).subtype
            (κ₂.comp (Subgroup.subgroupOfEquivOfLe hJΓ).toMonoidHom))) := by
  classical
  -- notation
  let β := S₁.b
  let L₁ := S₁.chain
  let L₂ := S₂.chain
  let J₁ := simpleJGroup L₁ S₁.n β q₁.tail 1
  let H₁ := simpleHGroup L₁ S₁.n β q₁.tail 1
  let K₁ := simpleJ L₁ S₁.n β q₁.tail
  let J₂ := simpleJGroup L₂ S₂.n S₂.b q₂.tail 1
  let H₂ := simpleHGroup L₂ S₂.n S₂.b q₂.tail 1
  let K₂ := simpleJ L₂ S₂.n S₂.b q₂.tail
  let U := L₂.unitFiltration 1
  let B := centralizerUnitGroup β
  let UB := relativeUnitFiltration L₂ β 1
  let UB₀ := relativeUnitFiltration L₂ β 0
  let Q := UB ⊔ J₁
  let P := UB₀ ⊔ J₁
  let Γ := UB₀ ⊔ U
  have := hη₁.1
  have := hη₂.1
  have := hη₁.2.2.1
  have := hη₂.2.2.1
  have := hκ₁.1
  have : Nontrivial W₂ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ J₂) η₂.asModule
  -- Heisenberg facts
  obtain ⟨hscalar₁, hfin₁, hI₁, -, htrace₁⟩ := heisenberg_facts hψ S₁ h0₁ hs₁ q₁ hθ₁ hη₁
  obtain ⟨hscalar₂, hfin₂, hI₂', hB₂', htrace₂⟩ := heisenberg_facts hψ S₂ h0₂ hs₂ q₂ hθ₂ hη₂
  -- inclusions
  have hJ₁U : J₁ ≤ U := (simpleJGroup_le_unitFiltration _ _ _ _ 1).trans
    (LatticeChain.refinement_unitFiltration_bounds hrefine).2
  have hJ₁Q : J₁ ≤ Q := le_sup_right
  have hUBU : UB ≤ U := inf_le_right
  have hQU : Q ≤ U := sup_le hUBU hJ₁U
  have hH₁J₁ : H₁ ≤ J₁ := simpleHGroup_le_simpleJGroup _ _ _ _ 1
  have hH₂J₂ : H₂ ≤ J₂ := simpleHGroup_le_simpleJGroup _ _ _ _ 1
  have hJ₂U : J₂ ≤ U := simpleJGroup_le_unitFiltration _ _ _ _ 1
  have hUBQ : UB ≤ Q := le_sup_left
  have hBU : ∀ b ∈ B, b ∈ U → b ∈ UB := fun b hb hu => ⟨hb, hu⟩
  have hBβ (b : G) (hbB : b ∈ B) : b ∈ centralizerUnitGroup S₂.b := by rw [hb]; exact hbB
  -- finite indices
  obtain ⟨k₁, hk₁, hdeep₁⟩ :=
    exists_unitFiltration_le_simpleJGroup_of_refinement hψ hrefine S₁.n β q₁.tail hθ₁
  obtain ⟨k₂, hk₂, hdeep₂⟩ := exists_unitFiltration_le_simpleHGroup_one hψ L₂ S₂.n S₂.b q₂.tail hθ₂
  have hQrel : Q.relIndex U ≠ 0 := relIndex_unitFiltration_one_ne_zero_of_le hk₁ (hdeep₁.trans hJ₁Q)
  have hJ₂rel : J₂.relIndex U ≠ 0 :=
    relIndex_unitFiltration_one_ne_zero_of_le hk₂ (hdeep₂.trans hH₂J₂)
  have hQfin : (Q.subgroupOf U).FiniteIndex := ⟨hQrel⟩
  have hJ₂fin : (J₂.subgroupOf U).FiniteIndex := ⟨hJ₂rel⟩
  have := hfin₂
  -- agreement of the characters
  have hagree' : ∀ (a : H₂) (b : H₁), (a : G) = b → θ₂ a = θ₁ b := by
    intro a b hab
    obtain ⟨h₁, h₂, h⟩ := hagree ⟨b, b.2, hab ▸ a.2⟩
    have e1 : (⟨(b : G), h₂⟩ : H₂) = a := Subtype.ext hab.symm
    rw [mul_one, e1] at h
    exact Units.ext h.symm
  -- normality of `H¹₁` in `J¹₁`
  have hnorm₁ : ∀ (j : J₁) (a : H₁), (j : G) * a * (j : G)⁻¹ ∈ H₁ := by
    intro j a
    have hj : (j : G) ∈ Subgroup.normalizer (H₁ : Set G) :=
      ((simpleStratumGroupProperties F V S₁ h0₁ hs₁ q₁).2.2.2.1 0).2.2
        (simpleJGroup_one_le_simpleJ _ _ _ _ j.2)
    exact (Subgroup.mem_normalizer_iff.mp hj a).mp a.2
  -- finite index of intertwining domains
  have hdom₂ : ∀ y ∈ B, ((intertwiningDomain J₂ J₂ y).subgroupOf J₂).FiniteIndex :=
    fun y _ => intertwiningDomain_finiteIndex_of_le L₂ hJ₂U hk₂ (hdeep₂.trans hH₂J₂) y
  -- the relative double cosets, BK93 (1.6.1)
  have hdc : ∀ y ∈ B, ∀ u ∈ U, ∀ v ∈ U, u * y * v ∈ B →
      ∃ u' ∈ UB, ∃ v' ∈ UB, u * y * v = u' * y * v' := by
    intro y hy u hu v hv huv
    obtain ⟨hE, hnormE⟩ := hs₂.1.1
    have hdc0 := relativeUnitDoubleCoset F V L₂ S₂.b hE hnormE 1 le_rfl y (hBβ y hy)
    dsimp only at hdc0
    rw [hb] at hdc0
    have hmem : u * y * v ∈ ((U : Set G) * {y} * (U : Set G)) ∩ (B : Set G) :=
      ⟨Set.mem_mul.mpr ⟨u * y, Set.mem_mul.mpr ⟨u, hu, y, Set.mem_singleton y, rfl⟩, v, hv, rfl⟩,
        huv⟩
    rw [hdc0] at hmem
    obtain ⟨uy, huy, v', hv', heq⟩ := Set.mem_mul.mp hmem
    obtain ⟨u', hu', y', hy', rfl⟩ := Set.mem_mul.mp huy
    rw [Set.mem_singleton_iff] at hy'
    subst hy'
    exact ⟨u', hu', v', hv', heq.symm⟩
  -- a deep normal subgroup of `J¹₁` acting trivially
  obtain ⟨c₁, hc₁, hdeepθ₁⟩ := simpleCharacter_trivial_on_deep_units L₁ S₁.n hψ β q₁.tail 0 hθ₁
  obtain ⟨c₂, hc₂, hdeepθ₂⟩ :=
    simpleCharacter_trivial_on_deep_units L₂ S₂.n hψ S₂.b q₂.tail 0 hθ₂
  let c := max c₁ c₂
  have hc : 1 ≤ c := le_max_of_le_left hc₁
  let m := L₂.period * c
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero L₂.period_pos.ne' (by omega))
  have hm₁ : L₂.unitFiltration m ≤ L₁.unitFiltration c₁ :=
    (LatticeChain.unitFiltration_period_mul_le_of_refinement hrefine hc).trans
      (L₁.unitFiltration_antitone ((le_max_left c₁ c₂).trans
        (Nat.le_mul_of_pos_left c L₁.period_pos)))
  have hm₂ : L₂.unitFiltration m ≤ L₂.unitFiltration c₂ :=
    L₂.unitFiltration_antitone ((le_max_right c₁ c₂).trans (Nat.le_mul_of_pos_left c L₂.period_pos))
  have hconjU : ∀ x ∈ L₂.unitFiltration 0, ∀ g ∈ L₂.unitFiltration m,
      x * g * x⁻¹ ∈ L₂.unitFiltration m := by
    intro x hx g hg
    have hxs : x ∈ Subgroup.normalizer (L₂.unitFiltration m : Set G) := by
      rw [(normalizer F V L₂).2.2.1 m]
      exact ((normalizer F V L₂).1 0).1 hx
    exact (Subgroup.mem_normalizer_iff.mp hxs g).mp hg
  let N : Subgroup J₁ := (L₂.unitFiltration m).subgroupOf J₁
  have : N.Normal := ⟨fun n hn j => hconjU j (L₂.unitFiltration_antitone (Nat.zero_le 1)
    (hJ₁U j.2)) n hn⟩
  have : N.FiniteIndex := ⟨fun h0 => (L₂.relIndex_unitFiltration_one_ne_zero hm)
    (Subgroup.relIndex_eq_zero_of_le_right hJ₁U h0)⟩
  have hNH : N ≤ H₁.subgroupOf J₁ := fun n hn => (hdeepθ₁ n (hm₁ hn)).1
  have hNη₁ : N ≤ η₁.ker := by
    intro n hn
    obtain ⟨hnH, hθn⟩ := hdeepθ₁ n (hm₁ hn)
    rw [MonoidHom.mem_ker]
    have h1 := hscalar₁ ⟨n, hnH⟩
    rw [hθn, Units.val_one, one_smul] at h1
    exact h1
  have hNΛ : ∀ n : J₁, n ∈ N → coindOfLe hJ₂U η₂ ⟨n, hQU (hJ₁Q n.2)⟩ = 1 := by
    intro n hn
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.1 (x * ⟨n, hQU (hJ₁Q n.2)⟩) = f.1 x
    have hxn : (x : G) * n * (x : G)⁻¹ ∈ L₂.unitFiltration m :=
      hconjU x (L₂.unitFiltration_antitone (Nat.zero_le 1) x.2) n hn
    obtain ⟨hxnH, hθxn⟩ := hdeepθ₂ _ (hm₂ hxn)
    let d : J₂ := ⟨_, hH₂J₂ hxnH⟩
    have hsplit : x * ⟨n, hQU (hJ₁Q n.2)⟩ = (⟨d, hJ₂U d.2⟩ : U) * x := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, d]
      group
    rw [hsplit, coindV_apply_mul]
    have h1 := hscalar₂ ⟨_, hxnH⟩
    rw [hθxn, Units.val_one, one_smul] at h1
    change η₂ (Subgroup.inclusion hH₂J₂ ⟨_, hxnH⟩) (f.1 x) = f.1 x
    rw [h1]
    rfl
  -- the degree formula in the form needed
  have hdeg' : Module.finrank ℂ W₂ * (J₂.subgroupOf U).index =
      (Q.subgroupOf U).index * Module.finrank ℂ W₁ := by
    rw [Nat.mul_comm (Q.subgroupOf U).index]
    exact hdeg.symm
  -- BK93 (5.1.14) and (5.1.19)
  obtain ⟨ηQ, hext, ⟨E⟩, hηQB⟩ := exists_extension_coind_equiv hJ₁Q hQU hH₁J₁ hH₂J₂ hJ₂U hUBQ
    hBU η₁ η₂ θ₁ θ₂ hscalar₁ hscalar₂ htrace₁ htrace₂ hnorm₁ hagree' hI₁
    (fun b hbB => hB₂' b (hBβ b hbB)) hdom₂ hdc N hNH hNη₁ hNΛ hdeg'
  -- the restriction of `κ₁` to `Q` is `ηQ`
  have hUBUB₀ : UB ≤ UB₀ := inf_le_inf_left _ (L₂.unitFiltration_antitone (Nat.zero_le 1))
  have hUB₀K₁ : UB₀ ≤ K₁ := (relativeUnitFiltration_zero_le_of_refinement hrefine β).trans
    (relativeUnitFiltration_le_simpleJ L₁ S₁.n β q₁.tail)
  have hJ₁K₁ : J₁ ≤ K₁ := simpleJGroup_one_le_simpleJ _ _ _ _
  have hQK₁ : Q ≤ K₁ := sup_le (hUBUB₀.trans hUB₀K₁) hJ₁K₁
  have hQnorm : Q ≤ Subgroup.normalizer (J₁ : Set G) := by
    refine sup_le ?_ Subgroup.le_normalizer
    exact (hUBUB₀.trans (relativeUnitFiltration_zero_le_of_refinement hrefine β)).trans
      ((relativeUnitFiltration_le_relativeOrderNormalizer L₁ β 0).trans
        ((simpleStratumGroupProperties F V S₁ h0₁ hs₁ q₁).2.2.1 1).2)
  have hnormQ : ∀ q ∈ Q, ∀ j ∈ J₁, q * j * q⁻¹ ∈ J₁ :=
    fun q hq j hj => (Subgroup.mem_normalizer_iff.mp (hQnorm hq) j).mp hj
  have hone : ∀ y : G, Intertwines η₁ η₁ y →
      Module.finrank ℂ (intertwiningSpace η₁ η₁ y) = 1 := fun y hy =>
    heisenberg_intertwining_finrank_eq_one
      (heisenbergRepresentation_of.{uF, uV, uW₁, uW₁, uW₁} simpleCharacterPairing
        simpleCharacterIntertwining simpleStratumGroupProperties)
      simpleStratumLatticeProperties simpleStratumGroupProperties ψF hψ S₁ h0₁ hs₁ q₁ θ₁ hθ₁ η₁
      hη₁ y hy
  obtain ⟨e⟩ := hκ₁.2.2.1
  obtain ⟨eQ⟩ := nonempty_equiv_of_intertwined_extensions hJ₁Q hQK₁ hJ₁K₁ hnormQ η₁ hone κ₁ e
    (fun y hy => hκ₁.2.2.2 y hy) ηQ hext hηQB htriv
  -- the groups of the induction to `Γ`
  have hPK₁ : P ≤ K₁ := relativeUnitFiltration_sup_simpleJGroup_le_simpleJ hrefine S₁.n β q₁.tail
  have hPΓ₀ : P ≤ Γ :=
    relativeUnitFiltration_sup_simpleJGroup_le_sup_unitFiltration hrefine S₁.n β q₁.tail
  have hUB₀K₂ : UB₀ ≤ K₂ := by
    intro g hg
    have hg' : g ∈ relativeUnitFiltration L₂ S₂.b 0 := by rw [hb]; exact hg
    exact relativeUnitFiltration_le_simpleJ L₂ S₂.n S₂.b q₂.tail hg'
  have hK₂Γ : K₂ ≤ Γ := by
    intro g hg
    have := simpleJ_le_relativeUnitFiltration_sup S₂ h0₂ hs₂ q₂ hg
    rw [hb] at this
    exact this
  have hUΓ : U ≤ Γ := le_sup_right
  have hJ₂K₂ : J₂ ≤ K₂ := simpleJGroup_one_le_simpleJ _ _ _ _
  have hQP : Q ≤ P := sup_le_sup_right hUBUB₀ _
  have hPU : ∀ x ∈ P, x ∈ U → x ∈ Q := by
    intro x hx hxU
    obtain ⟨b', hb', j, hj, rfl⟩ := exists_mul_of_mem_sup_simpleJGroup S₁ h0₁ hs₁ q₁ hrefine hx hxU
    exact Q.mul_mem (le_sup_left (a := UB) hb') (le_sup_right (b := J₁) hj)
  have hΓUB : ∀ γ ∈ Γ, ∃ u ∈ U, ∃ d ∈ UB₀, γ = u * d := by
    intro γ hγ
    have hγ' : γ ∈ ((Γ : Subgroup G) : Set G) := hγ
    rw [coe_relativeUnitFiltration_sup_unitFiltration_one L₂ β] at hγ'
    obtain ⟨u, hu, d, hd, rfl⟩ := Set.mem_mul.mp hγ'
    exact ⟨u, hu, d, hd, rfl⟩
  have hΓdec : ∀ γ ∈ Γ, ∃ p ∈ P, ∃ u ∈ U, γ = p * u := by
    intro γ hγ
    obtain ⟨u, hu, d, hd, h⟩ := hΓUB γ⁻¹ (Γ.inv_mem hγ)
    refine ⟨d⁻¹, le_sup_left (a := UB₀) (UB₀.inv_mem hd), u⁻¹, U.inv_mem hu, ?_⟩
    rw [← mul_inv_rev, ← h, inv_inv]
  have hΓUP : ∀ γ ∈ Γ, ∃ u ∈ U, ∃ p ∈ P, γ = u * p := fun γ hγ => by
    obtain ⟨u, hu, d, hd, h⟩ := hΓUB γ hγ
    exact ⟨u, hu, d, le_sup_left (a := UB₀) hd, h⟩
  have hΓUK : ∀ γ ∈ Γ, ∃ u ∈ U, ∃ k ∈ K₂, γ = u * k := fun γ hγ => by
    obtain ⟨u, hu, d, hd, h⟩ := hΓUB γ hγ
    exact ⟨u, hu, d, hUB₀K₂ hd, h⟩
  have hPrel : P.relIndex U ≠ 0 := relIndex_ne_zero_of_le_left hQP hQrel
  have hK₂rel : K₂.relIndex U ≠ 0 := relIndex_ne_zero_of_le_left hJ₂K₂ hJ₂rel
  have : (P.subgroupOf Γ).FiniteIndex := ⟨relIndex_ne_zero_of_forall_mul hUΓ hΓUP hPrel⟩
  have : (K₂.subgroupOf Γ).FiniteIndex := ⟨relIndex_ne_zero_of_forall_mul hUΓ hΓUK hK₂rel⟩
  -- the intertwining of `η₂` inside `Γ`
  have hI₂Γ : ∀ x : Γ, Intertwines η₂ η₂ (x : G) → (x : G) ∈ K₂ := by
    intro x hx
    obtain ⟨j, hj, b', hb', j', hj', hxeq⟩ := hI₂' x hx
    have hb'eq : b' = j⁻¹ * x * j'⁻¹ := by rw [hxeq]; group
    have hb'Γ : b' ∈ Γ := by
      rw [hb'eq]
      exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (hUΓ (hJ₂U hj))) x.2) (Γ.inv_mem (hUΓ (hJ₂U hj')))
    obtain ⟨u, hu, d, hd, hud⟩ := hΓUB b' hb'Γ
    have huB : u ∈ B := by
      have hb'B : b' ∈ B := by
        have := hb'
        rw [hb] at this
        exact this
      have : u = b' * d⁻¹ := by rw [hud]; group
      rw [this]
      exact B.mul_mem hb'B (B.inv_mem hd.1)
    have hb'UB₀ : b' ∈ UB₀ := by
      rw [hud]
      exact UB₀.mul_mem (hUBUB₀ ⟨huB, hu⟩) hd
    rw [hxeq]
    exact K₂.mul_mem (K₂.mul_mem (hJ₂K₂ hj) (hUB₀K₂ hb'UB₀)) (hJ₂K₂ hj')
  -- the degree comparison over `Γ`
  have hidxP : (P.subgroupOf Γ).index = (Q.subgroupOf U).index :=
    index_subgroupOf_eq_of_forall_mul hUΓ hQP hPU hΓUP
  have hidxK : (K₂.subgroupOf Γ).index = (J₂.subgroupOf U).index :=
    index_subgroupOf_eq_of_forall_mul hUΓ hJ₂K₂
      (fun x hx hxU => mem_simpleJGroup_one_of_mem_simpleJ S₂ h0₂ hs₂ q₂ hx hxU) hΓUK
  have hX : Module.finrank ℂ X = Module.finrank ℂ W₁ := e.toLinearEquiv.finrank_eq
  have hdegΓ : Module.finrank ℂ X * (P.subgroupOf Γ).index =
      (K₂.subgroupOf Γ).index * Module.finrank ℂ W₂ := by
    rw [hX, hidxP, hidxK, Nat.mul_comm (J₂.subgroupOf U).index]
    exact hdeg
  -- BK93 (5.2.5)
  let σ := κ₁.comp (Subgroup.inclusion hPK₁)
  let eQ' : Representation.Equiv (σ.comp (Subgroup.inclusion hQP)) ηQ :=
    Representation.Equiv.mk eQ.toLinearEquiv fun q => eQ.toIntertwiningMap.isIntertwining' q
  obtain ⟨κ₂, hκ₂, ⟨E₂⟩⟩ := exists_extension_of_coind_equiv hQP hQU hPΓ₀ hUΓ hK₂Γ hJ₂K₂ hJ₂U hPU
    hΓdec σ η₂ ηQ eQ' E hI₂Γ hdegΓ
  exact ⟨κ₂, hκ₂, fun _ _ _ => ⟨E₂⟩⟩

/-- **BK93 (5.2.5) for nested orders, from the degree formula (5.1.17).** -/
theorem nestedBetaExtensionInduction_of_degree
    (hdeg : NestedHeisenbergDegreeStatement.{uF, uV, uW₁, uW₂}) :
    NestedBetaExtensionInductionStatement.{uF, uV, uW₁, uW₂, uX} := by
  intro F _ _ _ _ V _ _ ψF hψ S₁ S₂ hb h0₁ h0₂ hs₁ hs₂ hrefine q₁ q₂ θ₁ hθ₁ θ₂ hθ₂ hagree W₁ _ _
    η₁ hη₁ W₂ _ _ η₂ hη₂ X _ _ κ₁ hκ₁
  exact nestedBetaExtensionInduction_of_degree_of_triviality hψ S₁ S₂ hb h0₁ h0₂ hs₁ hs₂ hrefine
    q₁ q₂ θ₁ hθ₁ θ₂ hθ₂ hagree η₁ hη₁ η₂ hη₂ κ₁ hκ₁
    (hdeg F V ψF hψ S₁ S₂ hb h0₁ h0₂ hs₁ hs₂ hrefine q₁ q₂ θ₁ hθ₁ θ₂ hθ₂ W₁ η₁ hη₁ W₂ η₂ hη₂)
    (fun χ hJ hinv x => nested_character_eq_one S₁ S₂ hb hs₁ hs₂ hrefine q₁ χ hJ hinv x)

end Langlands.BushnellKutzko
