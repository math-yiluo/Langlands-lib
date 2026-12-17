import Langlands.Endoscopy.Packet.CoTempered
import Langlands.Endoscopy.Packet.ComponentDescent

/-! # Extending component characters across added blocks

Characters of the component quotient `𝒜 = A/(A⁰ + ⟨z⟩)` of a family of blocks are determined by
their values on the generators. When a family `ι` is enlarged by blocks `κ` none of which is
isomorphic to an old block, every character of the old quotient extends, with prescribed parities
on the new blocks subject to the central relation. For a single class of new blocks of even
number, as for `φ_GL ⊕ ᶜφ_GL^∨` in AGIKMS Lemma 7.1.3 (3), this gives exactly two extensions,
distinguished by their value at a new generator.
-/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical

private theorem parityCharacter_inj : Function.Injective parityCharacter := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  intro x y hxy
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl
  · rfl
  · norm_num [parityCharacter] at hxy
  · norm_num [parityCharacter] at hxy
  · rfl

namespace GoodFamily
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A character of the component quotient is determined by its values on the generators. -/
theorem addChar_ext (G : GoodFamily ι) {χ ψ : AddChar G.Full ℂ}
    (h : ∀ j, χ (G.gen j) = ψ (G.gen j)) : χ = ψ := by
  have hl : characterParity χ = characterParity ψ := by
    apply Submodule.linearMap_qext
    apply LinearMap.pi_ext
    intro j x
    have hx : (Pi.single j x : A ι) = x • e j := by
      funext k
      by_cases hk : k = j <;> simp [e, hk]
    simp only [LinearMap.comp_apply, hx, map_smul]
    congr 1
    apply parityCharacter_inj
    rw [characterParity_spec, characterParity_spec]
    exact h j
  ext x
  rw [← characterParity_spec χ x, ← characterParity_spec ψ x, hl]

/-- Characters of the component quotient take the values `±1`. -/
theorem addChar_sign {G : GoodFamily ι} (χ : AddChar G.Full ℂ) (x : G.Full) :
    χ x = 1 ∨ χ x = -1 := by
  rw [← characterParity_spec χ x]
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h (characterParity χ x) with hb | hb <;> rw [hb] <;> simp [parityCharacter]

/-- Extension across added blocks. Let `F` be a family on `ι ⊕ κ` whose isomorphisms among old
blocks are isomorphisms of `F₀` and in which no old block is isomorphic to a new one. A character
`χ₀` of `𝒜(F₀)` and parities `t` on the new blocks, constant on isomorphism classes and of sum
zero, come from a character of `𝒜(F)`. -/
theorem exists_extension (F₀ : GoodFamily ι) (F : GoodFamily (ι ⊕ κ))
    (hcompat : ∀ i i', F.iso.r (.inl i) (.inl i') → F₀.iso.r i i')
    (hcross : ∀ i k, ¬F.iso.r (.inl i) (.inr k))
    (χ₀ : AddChar F₀.Full ℂ) (t : κ → ZMod 2)
    (ht : ∀ k k', F.iso.r (.inr k) (.inr k') → t k = t k') (hsum : ∑ k, t k = 0) :
    ∃ ψ : AddChar F.Full ℂ, (∀ i, ψ (F.gen (.inl i)) = χ₀ (F₀.gen i)) ∧
      ∀ k, ψ (F.gen (.inr k)) = parityCharacter (t k) := by
  let L : A (ι ⊕ κ) →ₗ[ZMod 2] ZMod 2 :=
    (characterParity χ₀).comp
        (F₀.centralRelations.mkQ.comp (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inl)) +
      ∑ k, t k • LinearMap.proj (R := ZMod 2) (φ := fun _ : ι ⊕ κ => ZMod 2) (Sum.inr k)
  have hL : ∀ y, L y = characterParity χ₀ (F₀.centralRelations.mkQ (fun i => y (.inl i))) +
      ∑ k, t k * y (.inr k) := by
    intro y
    simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rfl
  have hinl : ∀ i, L (e (.inl i)) = characterParity χ₀ (F₀.gen i) := by
    intro i
    have h1 : (fun i' => (e (.inl i) : A (ι ⊕ κ)) (.inl i')) = e i := by
      funext i'
      simp [e]
    have h2 : ∑ k, t k * (e (.inl i) : A (ι ⊕ κ)) (.inr k) = 0 := by simp [e]
    rw [hL, h1, h2, add_zero]
    rfl
  have hinr : ∀ k, L (e (.inr k)) = t k := by
    intro k
    have h1 : (fun i => (e (.inr k) : A (ι ⊕ κ)) (.inl i)) = 0 := by
      funext i
      simp [e]
    have h2 : ∑ k', t k' * (e (.inr k) : A (ι ⊕ κ)) (.inr k') = t k := by simp [e]
    rw [hL, h1, h2, map_zero, map_zero, zero_add]
  have hz : L (z _) = 0 := by
    have h1 : (fun i => z (ι ⊕ κ) (.inl i)) = z ι := rfl
    have h2 : ∑ k, t k * z (ι ⊕ κ) (.inr k) = 0 := by
      simpa only [z, mul_one] using hsum
    rw [hL, h1, F₀.central_zero, map_zero, h2, add_zero]
  have hiso : ∀ j j', F.iso.r j j' → L (e j) = L (e j') := by
    intro j j' hr
    rcases j with i | k <;> rcases j' with i' | k'
    · rw [hinl, hinl, F₀.gen_eq (hcompat i i' hr)]
    · exact (hcross i k' hr).elim
    · exact (hcross i' k (F.iso.symm hr)).elim
    · rw [hinr, hinr, ht k k' hr]
  refine ⟨parityCharacter.compAddMonoidHom
    (F.centralRelations.liftQ L (F.descends L hiso hz)).toAddMonoidHom, ?_, ?_⟩
  · intro i
    change parityCharacter (L (e (.inl i))) = _
    rw [hinl, characterParity_spec]
  · intro k
    change parityCharacter (L (e (.inr k))) = _
    rw [hinr]

variable {Irr : Type*}

/-- Two-choice branching at a new generator `k₀`: every member of `P` whose character restricts
to `χ₀` on the old generators has value `±1` at `k₀`, and each value is taken by exactly one
such member. -/
def TwoChoiceBranching (F₀ : GoodFamily ι) (F : GoodFamily (ι ⊕ κ)) (P : PairedPacket Irr F.Full)
    (χ₀ : AddChar F₀.Full ℂ) (k₀ : κ) : Prop :=
  (∀ w, (∀ i, P.pairing w (F.gen (.inl i)) = χ₀ (F₀.gen i)) →
      P.pairing w (F.gen (.inr k₀)) = 1 ∨ P.pairing w (F.gen (.inr k₀)) = -1) ∧
    ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
      ∃! w, (∀ i, P.pairing w (F.gen (.inl i)) = χ₀ (F₀.gen i)) ∧
        P.pairing w (F.gen (.inr k₀)) = ε

/-- When the new blocks form a single isomorphism class with an even number of members and the
pairing of `P` is a bijection onto the characters of `𝒜(F)`, two-choice branching holds. -/
theorem twoChoiceBranching (F₀ : GoodFamily ι) (F : GoodFamily (ι ⊕ κ))
    (hcompat : ∀ i i', F.iso.r (.inl i) (.inl i') → F₀.iso.r i i')
    (hcross : ∀ i k, ¬F.iso.r (.inl i) (.inr k))
    (hone : ∀ k k', F.iso.r (.inr k) (.inr k')) (heven : Even (Fintype.card κ))
    (P : PairedPacket Irr F.Full) (hb : Function.Bijective P.pairing)
    (χ₀ : AddChar F₀.Full ℂ) (k₀ : κ) : TwoChoiceBranching F₀ F P χ₀ k₀ := by
  refine ⟨fun w _ => addChar_sign _ _, fun ε hε => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ZMod 2, parityCharacter s = ε := by
    rcases hε with rfl | rfl
    · exact ⟨0, by simp [parityCharacter]⟩
    · exact ⟨1, by simp [parityCharacter]⟩
  have hsum : ∑ _k : κ, s = 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ZMod.natCast_eq_zero_iff_even.mpr heven, zero_mul]
  obtain ⟨ψ, hψl, hψr⟩ := exists_extension F₀ F hcompat hcross χ₀ (fun _ => s)
    (fun _ _ _ => rfl) hsum
  obtain ⟨v, hv⟩ := hb.2 ψ
  refine ⟨v, ⟨fun i => by rw [hv, hψl], by rw [hv, hψr, hs]⟩, ?_⟩
  rintro v' ⟨hr, he⟩
  apply hb.1
  rw [hv]
  apply addChar_ext F
  rintro (i | k)
  · rw [hr i, hψl]
  · rw [F.gen_eq (hone k k₀), he, hψr, hs]

/-- The same branching for the co-tempered packet: the correction character multiplies the value
at `k₀` by a fixed sign, so each value of the co-tempered pairing at `k₀` is again taken by
exactly one member whose tempered character restricts to `χ₀`. -/
theorem twoChoiceBranching_coTempered {α Irr' : Type*} (F₀ : GoodFamily ι)
    (F : GoodFamily (ι ⊕ κ)) (D : α → α) (M : ι ⊕ κ → Multiset α)
    (h : ∀ j j', F.iso.r j j' → M j = M j') (dual : Irr → Irr')
    (hcompat : ∀ i i', F.iso.r (.inl i) (.inl i') → F₀.iso.r i i')
    (hcross : ∀ i k, ¬F.iso.r (.inl i) (.inr k))
    (hone : ∀ k k', F.iso.r (.inr k) (.inr k')) (heven : Even (Fintype.card κ))
    (P : PairedPacket Irr F.Full) (hb : Function.Bijective P.pairing)
    (χ₀ : AddChar F₀.Full ℂ) (k₀ : κ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    ∃! w, (∀ i, P.pairing w (F.gen (.inl i)) = χ₀ (F₀.gen i)) ∧
      (F.coTemperedPacket D M h P dual).pairing w (F.gen (.inr k₀)) = ε := by
  set c := F.overlapCharacter D M h (F.gen (.inr k₀))
  have hc : c * c = 1 := F.overlapCharacter_sq D M h _
  have hcε : c * ε = 1 ∨ c * ε = -1 := by
    rcases addChar_sign (F.overlapCharacter D M h) (F.gen (.inr k₀)) with h1 | h1 <;>
      rcases hε with rfl | rfl <;> simp [c, h1]
  have key : ∀ w, (F.coTemperedPacket D M h P dual).pairing w (F.gen (.inr k₀)) = ε ↔
      P.pairing w (F.gen (.inr k₀)) = c * ε := by
    intro w
    change c * P.pairing w (F.gen (.inr k₀)) = ε ↔ _
    constructor
    · intro hw
      rw [← hw, ← mul_assoc, hc, one_mul]
    · intro hw
      rw [hw, ← mul_assoc, hc, one_mul]
  obtain ⟨v, hv, hu⟩ := (twoChoiceBranching F₀ F hcompat hcross hone heven P hb χ₀ k₀).2 _ hcε
  exact ⟨v, ⟨hv.1, (key v).mpr hv.2⟩, fun v' hv' => hu v' ⟨hv'.1, (key v').mp hv'.2⟩⟩

end GoodFamily
end Langlands.Endoscopy.Packet
