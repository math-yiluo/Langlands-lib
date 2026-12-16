import Langlands.Endoscopy.Packet.ComponentProjection

/-! # Descent of the packet character through a projection of component groups -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical

private theorem parityCharacter_injective : Function.Injective parityCharacter := by
  intro x y
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> norm_num [parityCharacter]

section
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

private def bit (χ : AddChar M ℂ) (x : M) : ZMod 2 := if χ x = 1 then 0 else 1

private theorem bit_spec (χ : AddChar M ℂ) (x : M) : parityCharacter (bit χ x) = χ x := by
  have he : x + x = 0 := by
    rw [← two_smul (R := ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hs : χ x ^ 2 = 1 := by rw [sq, ← AddChar.map_add_eq_mul, he, AddChar.map_zero_eq_one]
  rcases sq_eq_one_iff.mp hs with h | h <;> norm_num [bit,h,parityCharacter]

/-- Encode a complex additive character on a vector space over the field of two
elements by the linear functional recording its negative values. -/
def characterParity (χ : AddChar M ℂ) : M →ₗ[ZMod 2] ZMod 2 where
  toFun := bit χ
  map_add' x y := by
    apply parityCharacter_injective
    rw [AddChar.map_add_eq_mul, bit_spec, bit_spec, bit_spec, AddChar.map_add_eq_mul]
  map_smul' a x := by
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h a with rfl | rfl <;> simp [bit, AddChar.map_zero_eq_one]

theorem characterParity_spec (χ : AddChar M ℂ) (x : M) :
    parityCharacter (characterParity χ x) = χ x := bit_spec χ x

end

namespace BlockProjection
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ ↪ ι}
    {F : GoodFamily ι} {G : GoodFamily κ} (h : Respects f F G) (χ : AddChar F.Full ℂ)

/-- Missing generators have trivial character and new isomorphisms preserve
character values on the old generators. -/
def Descendable (f : κ ↪ ι) (G : GoodFamily κ) : Prop :=
  (∀ i, i ∉ Set.range f → χ (F.gen i) = 1) ∧
  ∀ j k, G.iso.r j k → χ (F.gen (f j)) = χ (F.gen (f k))

private theorem ignore_missing (hχ : ∀ i, i ∉ Set.range f → χ (F.gen i) = 1) (x : A ι) :
    characterParity χ (F.centralRelations.mkQ (pad f (project f x))) =
      characterParity χ (F.centralRelations.mkQ x) := by
  have he (i : ι) : characterParity χ (F.centralRelations.mkQ (pad f (project f (e i)))) =
      characterParity χ (F.centralRelations.mkQ (e i)) := by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hi
      rw [project_e,pad_e]
    · rw [project_missing f hi,map_zero,map_zero,map_zero]
      apply parityCharacter_injective
      rw [AddChar.map_zero_eq_one,characterParity_spec]
      exact (hχ i hi).symm
  have hx : x = ∑ i, x i • e i := by funext j; simp [Finset.sum_apply,e]
  rw [hx]
  simp only [map_sum,map_smul,he]

/-- A complex character factors through the projection precisely under the two
generator tests. The resulting character is unique by surjectivity. -/
theorem Respects.factor_iff :
    (∃! ψ : AddChar G.Full ℂ, ∀ x, χ x = ψ (h.quotient x)) ↔ Descendable χ f G := by
  constructor
  · rintro ⟨ψ,hψ,_⟩
    constructor
    · intro i hi
      rw [hψ,h.quotient_missing hi,AddChar.map_zero_eq_one]
    · intro j k hjk
      rw [hψ,hψ (F.gen (f k)),h.quotient_gen,h.quotient_gen,G.gen_eq hjk]
  · rintro ⟨hm,hg⟩
    let L := (characterParity χ).comp (F.centralRelations.mkQ.comp (pad f))
    have hl : G.centralRelations ≤ LinearMap.ker L := by
      apply G.descends
      · intro j k hjk
        apply parityCharacter_injective
        simp only [L,LinearMap.comp_apply,pad_e,characterParity_spec]
        exact hg j k hjk
      · change characterParity χ (F.centralRelations.mkQ (pad f (project f (z ι)))) = 0
        rw [ignore_missing χ hm,F.central_zero,map_zero]
    let ψ := parityCharacter.compAddMonoidHom (G.centralRelations.liftQ L hl).toAddMonoidHom
    have hψ (x : F.Full) : χ x = ψ (h.quotient x) := by
      obtain ⟨x,rfl⟩ := F.centralRelations.mkQ_surjective x
      change χ _ = parityCharacter (characterParity χ (F.centralRelations.mkQ (pad f (project f x))))
      rw [ignore_missing χ hm,characterParity_spec]
    refine ⟨ψ,hψ,?_⟩
    intro ψ' hψ'
    ext y
    obtain ⟨x,rfl⟩ := h.surjective y
    exact (hψ' x).symm.trans (hψ x)

end BlockProjection
end Langlands.Endoscopy.Packet
