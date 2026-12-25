import Langlands.Endoscopy.Tempered.NormalizerCharacterStatement
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Proof of descent for normalizer characters -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o

namespace NormalizerCharacter
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.Presentation x)

/-- A character trivial on unsigned permutations takes equal values at the sign changes of two
positions with the same block class: the transposition of the two positions conjugates one sign
change to the other. -/
private theorem permute (χ : p.Normalizer →* ℂ) (hp : ∀ σ, χ (p.permGen σ) = 1)
    {j k : Fin p.t} (h : p.gl j = p.gl k) : χ (p.reflGen j) = χ (p.reflGen k) := by
  let σ : p.blockStabilizer := ⟨Equiv.swap j k, by
    intro t
    by_cases ht : t = j
    · subst t
      simpa using h.symm
    by_cases ht' : t = k
    · subst t
      simpa using h
    rw [Equiv.swap_apply_of_ne_of_ne ht ht']⟩
  have he : p.permGen σ * p.reflGen j = p.reflGen k * p.permGen σ := by
    refine Prod.ext rfl (PacketTable.Presentation.Weyl.ext ?_ ?_)
    · change (0 : Fin p.t → ZMod 2) + Pi.single j 1 ∘ ⇑σ.val⁻¹ =
        Pi.single k 1 + (0 : Fin p.t → ZMod 2) ∘ ⇑(1 : Equiv.Perm (Fin p.t))⁻¹
      funext t
      have ht : σ.val.symm t = j ↔ t = k := by
        rw [Equiv.symm_apply_eq]
        simp [σ]
      simp [Pi.single_apply, ht]
    · change σ.val * 1 = 1 * σ.val
      simp
  simpa only [map_mul, hp, one_mul, mul_one] using congrArg χ he

/-- `parityCharacter` is injective on `ZMod 2`. -/
private theorem parity_inj : Function.Injective parityCharacter := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  intro a b hab
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> norm_num [parityCharacter] at *

/-- Every occurrence generator of the full component quotient is in the image of `componentHom`:
a retained occurrence comes from a residual generator, an inserted one from a good sign change. -/
private theorem component_gen (i : (B.P x).I) :
    ∃ n, p.componentHom n = Multiplicative.ofAdd ((B.P x).family.gen i) := by
  obtain ⟨k, rfl⟩ := p.places.surjective i
  rcases k with k | ⟨j,b⟩
  · refine ⟨p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k)), ?_⟩
    rw [p.componentHom_residual, toAdd_ofAdd, p.blockInclusion.inclusion_gen]
    rfl
  · refine ⟨p.reflGen j.val, ?_⟩
    rw [p.componentHom_refl_good j.val j.property, p.gen_place (j := j) (k := j) rfl false b]

end NormalizerCharacter

open NormalizerCharacter in
/-- A character of the normalizer that is trivial on unsigned permutations and on bad sign changes,
and agrees on good sign changes with the residual generators of the same block, is the pullback of
exactly one character of the full component quotient. -/
theorem normalizerCharacter : NormalizerCharacterStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B x p χ hp hb hc
  let χ₀ : AddChar (B.P p.residual).family.Full ℂ :=
    AddChar.toMonoidHomEquiv.symm (χ.comp p.residualGen)
  let χ₁ : AddChar (Fin p.t → ZMod 2) ℂ :=
    AddChar.toMonoidHomEquiv.symm (χ.comp p.flipGen)
  let a (k : (B.P p.residual).I) := characterParity χ₀ ((B.P p.residual).family.gen k)
  let b (j : Fin p.t) := characterParity χ₁ (Pi.single j 1)
  let v (k : (B.P x).I) : ZMod 2 := Sum.elim a (fun j => b j.1.val) (p.places.symm k)
  let L : A (B.P x).I →ₗ[ZMod 2] ZMod 2 :=
    ∑ k, v k • LinearMap.proj (R := ZMod 2) (φ := fun _ : (B.P x).I => ZMod 2) k
  have hL (k : (B.P x).I) : L (e k) = v k := by
    simp [L, LinearMap.sum_apply, e]
  have ha (k : (B.P p.residual).I) : L (e (p.places (.inl k))) = a k := by
    rw [hL]
    simp [v]
  have hf (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (d : Bool) :
      L (e (p.places (.inr (j,d)))) = b j.val := by
    rw [hL]
    simp [v]
  have hba (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (k : (B.P p.residual).I)
      (h : p.gl j.val = (B.P p.residual).block k) : b j.val = a k := by
    apply parity_inj
    simp only [b, a, characterParity_spec]
    exact hc j.val j.property k h
  have hi : ∀ m n, (B.P x).family.iso.r m n → L (e m) = L (e n) := by
    intro m n h
    change (B.P x).block m = (B.P x).block n at h
    obtain ⟨m, rfl⟩ := p.places.surjective m
    obtain ⟨n, rfl⟩ := p.places.surjective n
    rcases m with k | ⟨j,d⟩ <;> rcases n with k' | ⟨j',d'⟩
    · rw [p.keeps, p.keeps] at h
      rw [ha, ha]
      exact congrArg (characterParity χ₀) ((B.P p.residual).family.gen_eq h)
    · rw [p.keeps, p.inserts] at h
      rw [ha, hf, hba j' k h.symm]
    · rw [p.inserts, p.keeps] at h
      rw [hf, ha, hba j k' h]
    · rw [p.inserts, p.inserts] at h
      rw [hf, hf]
      apply parity_inj
      simp only [b, characterParity_spec]
      exact permute p χ hp h
  have hz : L (z _) = 0 := by
    have hs {ι : Type i} [Fintype ι] : z ι = ∑ i : ι, e i := by
      funext k
      simp [z, e, Finset.sum_apply]
    rw [hs, map_sum, ← Equiv.sum_comp p.places, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h₀ : ∑ k, a k = 0 := by
      change ∑ k, characterParity χ₀ ((B.P p.residual).family.centralRelations.mkQ (e k)) = _
      rw [← map_sum, ← map_sum, ← hs, GoodFamily.central_zero, map_zero]
    simp only [ha, h₀, Fintype.sum_bool, hf, CharTwo.add_self_eq_zero, Finset.sum_const_zero]
  let θ : AddChar (B.P x).family.Full ℂ := parityCharacter.compAddMonoidHom
    ((B.P x).family.centralRelations.liftQ L ((B.P x).family.descends L hi hz)).toAddMonoidHom
  have hθ (k : (B.P x).I) : θ ((B.P x).family.gen k) = parityCharacter (L (e k)) := rfl
  have hres : θ.compAddMonoidHom p.blockInclusion.inclusion.toAddMonoidHom = χ₀ := by
    apply (B.P p.residual).family.addChar_ext
    intro k
    rw [AddChar.compAddMonoidHom_apply]
    change θ (p.blockInclusion.inclusion ((B.P p.residual).family.gen k)) = _
    rw [p.blockInclusion.inclusion_gen, hθ]
    change parityCharacter (L (e (p.places (.inl k)))) = _
    rw [ha, show a k = characterParity χ₀ _ from rfl, characterParity_spec]
  have he : θ.toMonoidHom.comp p.componentHom = χ := by
    apply MonoidHom.eq_of_eqOn_dense p.closure_generators
    rintro _ ((⟨k,rfl⟩ | ⟨σ,rfl⟩) | ⟨j,rfl⟩)
    · rw [MonoidHom.comp_apply, p.componentHom_residual]
      exact congrArg (fun f : AddChar _ ℂ => f k.toAdd) hres
    · rw [MonoidHom.comp_apply, p.componentHom_perm, map_one, hp]
    · by_cases h : B.C.goodType (B.P x).group (p.gl j)
      · rw [MonoidHom.comp_apply, p.componentHom_refl_good j h, AddChar.toMonoidHom_apply,
          toAdd_ofAdd, hθ, hf]
        exact characterParity_spec χ₁ (Pi.single j 1)
      · rw [MonoidHom.comp_apply, p.componentHom_refl_bad j h, map_one, hb j h]
  refine ⟨θ, he, ?_⟩
  intro ψ hψ
  apply (B.P x).family.addChar_ext
  intro k
  obtain ⟨n, hn⟩ := component_gen p k
  have h := DFunLike.congr_fun (hψ.trans he.symm) n
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hn] at h
  exact h

end Langlands.Endoscopy.Tempered
