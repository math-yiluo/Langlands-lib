import Mathlib.GroupTheory.Index
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Ratios of relative indices of commensurable additive subgroups -/

noncomputable section

namespace Langlands.BushnellKutzko

universe uX uY

section Ratio

variable {X : Type uX} [AddCommGroup X]

/-- The generalized index `(P : Q) = [P : P ∩ Q] / [Q : P ∩ Q]` of BK93, printed p. 158. -/
def indexRatio (P Q : AddSubgroup X) : ℚ := (Q.relIndex P : ℚ) / (P.relIndex Q : ℚ)

theorem indexRatio_self (P : AddSubgroup X) : indexRatio P P = 1 := by
  simp [indexRatio]

theorem indexRatio_symm (P Q : AddSubgroup X) : indexRatio Q P = (indexRatio P Q)⁻¹ := by
  simp [indexRatio, inv_div]

/-- The generalized index may be computed over any common subgroup of finite index. -/
theorem indexRatio_eq_of_le {P Q D : AddSubgroup X} (hDP : D ≤ P) (hDQ : D ≤ Q)
    (hP : D.relIndex P ≠ 0) :
    indexRatio P Q = (D.relIndex P : ℚ) / (D.relIndex Q : ℚ) := by
  have hD : D ≤ P ⊓ Q := le_inf hDP hDQ
  have h₁ := AddSubgroup.relIndex_mul_relIndex D (P ⊓ Q) P hD inf_le_left
  have h₂ := AddSubgroup.relIndex_mul_relIndex D (P ⊓ Q) Q hD inf_le_right
  rw [AddSubgroup.inf_relIndex_left] at h₁
  rw [AddSubgroup.inf_relIndex_right] at h₂
  have hc : (D.relIndex (P ⊓ Q) : ℚ) ≠ 0 := by
    intro h
    apply hP
    rw [← h₁]
    simp only [Nat.cast_eq_zero] at h
    rw [h, zero_mul]
  rw [indexRatio, ← h₁, ← h₂, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hc]

/-- The generalized index may be computed in any common supergroup in which both have
finite index. -/
theorem indexRatio_eq_of_ge {P Q Z : AddSubgroup X} (hPZ : P ≤ Z) (hQZ : Q ≤ Z)
    (hP : P.relIndex Z ≠ 0) (hQ : Q.relIndex Z ≠ 0) :
    indexRatio P Q = (Q.relIndex Z : ℚ) / (P.relIndex Z : ℚ) := by
  have hD : (P ⊓ Q).relIndex Z ≠ 0 := AddSubgroup.relIndex_inf_ne_zero hP hQ
  have h₁ := AddSubgroup.relIndex_mul_relIndex (P ⊓ Q) P Z inf_le_left hPZ
  have h₂ := AddSubgroup.relIndex_mul_relIndex (P ⊓ Q) Q Z inf_le_right hQZ
  have hDP : (P ⊓ Q).relIndex P ≠ 0 := fun h => hD (by rw [← h₁, h, zero_mul])
  have hDQ : (P ⊓ Q).relIndex Q ≠ 0 := fun h => hD (by rw [← h₂, h, zero_mul])
  rw [indexRatio_eq_of_le inf_le_left inf_le_right hDP]
  have hPq : (P.relIndex Z : ℚ) ≠ 0 := by exact_mod_cast hP
  have hDq : ((P ⊓ Q).relIndex Q : ℚ) ≠ 0 := by exact_mod_cast hDQ
  rw [div_eq_div_iff hDq hPq]
  have h : ((P ⊓ Q).relIndex P : ℚ) * P.relIndex Z = (P ⊓ Q).relIndex Q * Q.relIndex Z := by
    exact_mod_cast h₁.trans h₂.symm
  rw [h, mul_comm]

theorem indexRatio_mul {P Q R : AddSubgroup X} (hPQ : Q.relIndex P ≠ 0) (hQP : P.relIndex Q ≠ 0)
    (hQR : R.relIndex Q ≠ 0) (hRQ : Q.relIndex R ≠ 0) :
    indexRatio P Q * indexRatio Q R = indexRatio P R := by
  let D := P ⊓ Q ⊓ R
  have hDQ : D.relIndex Q ≠ 0 := by
    have h := AddSubgroup.relIndex_inf_ne_zero (H := P ⊓ Q) (K := Q ⊓ R) (L := Q)
      (by rwa [AddSubgroup.inf_relIndex_right]) (by rwa [AddSubgroup.inf_relIndex_left])
    have he : P ⊓ Q ⊓ (Q ⊓ R) = D := by
      ext x
      simp only [D, AddSubgroup.mem_inf]
      tauto
    rwa [he] at h
  have hDP : D.relIndex P ≠ 0 := by
    have h₁ : D.relIndex (P ⊓ Q) ≠ 0 := by
      have h := AddSubgroup.relIndex_inter_ne_zero (J := Q ⊓ R) (K := Q)
        (by rwa [AddSubgroup.inf_relIndex_left]) P
      have he : Q ⊓ R ⊓ P = D := by simp only [D, inf_comm, inf_left_comm]
      have he' : Q ⊓ P = P ⊓ Q := inf_comm _ _
      rwa [he, he'] at h
    rw [← AddSubgroup.relIndex_mul_relIndex D (P ⊓ Q) P inf_le_left inf_le_left]
    exact mul_ne_zero h₁ (by rwa [AddSubgroup.inf_relIndex_left])
  have hDR : D.relIndex R ≠ 0 := by
    have h₁ : D.relIndex (Q ⊓ R) ≠ 0 := by
      have h := AddSubgroup.relIndex_inter_ne_zero (J := P ⊓ Q) (K := Q)
        (by rwa [AddSubgroup.inf_relIndex_right]) R
      exact h
    rw [← AddSubgroup.relIndex_mul_relIndex D (Q ⊓ R) R
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right) inf_le_right]
    exact mul_ne_zero h₁ (by rwa [AddSubgroup.inf_relIndex_right])
  have hDP' : D ≤ P := inf_le_left.trans inf_le_left
  have hDQ' : D ≤ Q := inf_le_left.trans inf_le_right
  have hDR' : D ≤ R := inf_le_right
  rw [indexRatio_eq_of_le hDP' hDQ' hDP, indexRatio_eq_of_le hDQ' hDR' hDQ,
    indexRatio_eq_of_le hDP' hDR' hDP]
  have hq : (D.relIndex Q : ℚ) ≠ 0 := by exact_mod_cast hDQ
  rw [div_mul_div_comm, mul_comm (D.relIndex P : ℚ), mul_div_mul_left _ _ hq]

/-- The relative index of nested subgroups is the product of the relative indices of the
kernel parts and of the images. -/
theorem relIndex_eq_ker_mul_map {Y : Type uY} [AddCommGroup Y] (f : X →+ Y)
    {D P : AddSubgroup X} (hDP : D ≤ P) :
    D.relIndex P = (D ⊓ f.ker).relIndex (P ⊓ f.ker) * (D.map f).relIndex (P.map f) := by
  have hmap : (D.map f).relIndex (P.map f) = (D ⊔ f.ker).relIndex P := by
    have hs : P ⊔ (D ⊔ f.ker) = P ⊔ f.ker := by
      rw [← sup_assoc, sup_eq_left.mpr hDP]
    rw [AddSubgroup.relIndex_map_map, ← hs, AddSubgroup.relIndex_sup_right]
  have hmod : (D ⊔ f.ker) ⊓ P = D ⊔ (f.ker ⊓ P) := by
    apply le_antisymm
    · intro x ⟨hx, hxP⟩
      obtain ⟨d, hd, k, hk, rfl⟩ := AddSubgroup.mem_sup.mp hx
      have hkP : k ∈ P := by
        have := P.sub_mem hxP (hDP hd)
        rwa [add_sub_cancel_left] at this
      exact AddSubgroup.add_mem_sup hd ⟨hk, hkP⟩
    · exact sup_le (le_inf le_sup_left hDP) (inf_le_inf_right _ le_sup_right)
  have he : D ⊓ (f.ker ⊓ P) = D ⊓ f.ker := by
    ext x
    simp only [AddSubgroup.mem_inf]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hDP h.1⟩⟩
  have hker : D.relIndex (D ⊔ (f.ker ⊓ P)) = (D ⊓ f.ker).relIndex (P ⊓ f.ker) := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right D (f.ker ⊓ P), he,
      inf_comm f.ker P]
  rw [hmap, ← AddSubgroup.relIndex_mul_relIndex D ((D ⊔ f.ker) ⊓ P) P
    (le_inf le_sup_left hDP) inf_le_right, AddSubgroup.inf_relIndex_right, hmod, hker, mul_comm]

/-- The generalized index is multiplicative along the kernel and image of a homomorphism. -/
theorem indexRatio_eq_ker_mul_map {Y : Type uY} [AddCommGroup Y] (f : X →+ Y)
    {P Q : AddSubgroup X} (hPQ : Q.relIndex P ≠ 0) (hQP : P.relIndex Q ≠ 0) :
    indexRatio P Q = indexRatio (P ⊓ f.ker) (Q ⊓ f.ker) * indexRatio (P.map f) (Q.map f) := by
  let D := P ⊓ Q
  have hP := relIndex_eq_ker_mul_map f (D := D) (P := P) inf_le_left
  have hQ := relIndex_eq_ker_mul_map f (D := D) (P := Q) inf_le_right
  have hDP : D.relIndex P ≠ 0 := by rwa [AddSubgroup.inf_relIndex_left]
  have hDQ : D.relIndex Q ≠ 0 := by rwa [AddSubgroup.inf_relIndex_right]
  have hkP : (D ⊓ f.ker).relIndex (P ⊓ f.ker) ≠ 0 := fun h => hDP (by rw [hP, h, zero_mul])
  have hkQ : (D ⊓ f.ker).relIndex (Q ⊓ f.ker) ≠ 0 := fun h => hDQ (by rw [hQ, h, zero_mul])
  have hmP : (D.map f).relIndex (P.map f) ≠ 0 := fun h => hDP (by rw [hP, h, mul_zero])
  have hmQ : (D.map f).relIndex (Q.map f) ≠ 0 := fun h => hDQ (by rw [hQ, h, mul_zero])
  have hDk : D ⊓ f.ker = (P ⊓ f.ker) ⊓ (Q ⊓ f.ker) := by
    simp only [D, inf_assoc, inf_left_comm f.ker, inf_idem]
  rw [indexRatio_eq_of_le inf_le_left inf_le_right hDP,
    indexRatio_eq_of_le (D := D ⊓ f.ker) (inf_le_inf_right _ inf_le_left)
      (inf_le_inf_right _ inf_le_right) hkP,
    indexRatio_eq_of_le (D := D.map f) (AddSubgroup.map_mono inf_le_left)
      (AddSubgroup.map_mono inf_le_right) hmP, hP, hQ]
  push_cast
  rw [mul_div_mul_comm]

/-- The generalized index is preserved by injective homomorphisms. -/
theorem indexRatio_map_of_injective {Y : Type uY} [AddCommGroup Y] {f : X →+ Y}
    (hf : Function.Injective f) (P Q : AddSubgroup X) :
    indexRatio (P.map f) (Q.map f) = indexRatio P Q := by
  rw [indexRatio, indexRatio, AddSubgroup.relIndex_map_map_of_injective _ _ hf,
    AddSubgroup.relIndex_map_map_of_injective _ _ hf]

theorem indexRatio_ne_zero {P Q : AddSubgroup X} (hPQ : Q.relIndex P ≠ 0)
    (hQP : P.relIndex Q ≠ 0) : indexRatio P Q ≠ 0 :=
  div_ne_zero (by exact_mod_cast hPQ) (by exact_mod_cast hQP)

theorem indexRatio_mul_symm {P Q : AddSubgroup X} (hPQ : Q.relIndex P ≠ 0)
    (hQP : P.relIndex Q ≠ 0) : indexRatio P Q * indexRatio Q P = 1 := by
  rw [indexRatio_symm P Q, mul_inv_cancel₀ (indexRatio_ne_zero hPQ hQP)]

/-- The index computation of BK93 (5.1.2), printed pp. 159–160, in abstract form. A map `f`
cuts out `a(J)` from the dual `Hd` of `H` and sends `Hd` onto `O`; the kernel of `a` meets `J` in
`Q`; duality reverses the indices of `H` and the indices relating `O` and `Q`. -/
theorem indexRatio_mul_eq_sq_of_exact {Y : Type uY} [AddCommGroup Y]
    (f : X →+ Y) (a : X →+ X) {J₁ J₂ H₁ H₂ Q₁ Q₂ Hd₁ Hd₂ : AddSubgroup X} {O₁ O₂ : AddSubgroup Y}
    (hHd₁ : Hd₁ ⊓ f.ker = J₁.map a) (hHd₂ : Hd₂ ⊓ f.ker = J₂.map a)
    (hO₁ : Hd₁.map f = O₁) (hO₂ : Hd₂.map f = O₂)
    (hQ₁ : J₁ ⊓ a.ker = Q₁) (hQ₂ : J₂ ⊓ a.ker = Q₂)
    (hH : indexRatio H₁ H₂ = indexRatio Hd₂ Hd₁) (hOQ : indexRatio O₂ O₁ = indexRatio Q₁ Q₂)
    (hJ₁₂ : J₂.relIndex J₁ ≠ 0) (hJ₂₁ : J₁.relIndex J₂ ≠ 0)
    (hD₁₂ : Hd₂.relIndex Hd₁ ≠ 0) (hD₂₁ : Hd₁.relIndex Hd₂ ≠ 0)
    (hQ₁₂ : Q₂.relIndex Q₁ ≠ 0) (hQ₂₁ : Q₁.relIndex Q₂ ≠ 0) :
    indexRatio J₁ J₂ * indexRatio H₁ H₂ = indexRatio Q₁ Q₂ ^ 2 := by
  have hdual := indexRatio_eq_ker_mul_map f hD₂₁ hD₁₂
  rw [hHd₁, hHd₂, hO₁, hO₂, hOQ] at hdual
  have hJ := indexRatio_eq_ker_mul_map a hJ₂₁ hJ₁₂
  rw [hQ₁, hQ₂] at hJ
  have hQ : indexRatio Q₂ Q₁ * indexRatio Q₁ Q₂ = 1 := indexRatio_mul_symm hQ₂₁ hQ₁₂
  have hJJ : indexRatio J₁ J₂ * indexRatio J₂ J₁ = 1 := indexRatio_mul_symm hJ₁₂ hJ₂₁
  rw [hH, hdual]
  calc indexRatio J₁ J₂ * (indexRatio (J₂.map a) (J₁.map a) * indexRatio Q₁ Q₂)
      = indexRatio J₁ J₂ * ((indexRatio Q₂ Q₁ * indexRatio Q₁ Q₂) *
          indexRatio (J₂.map a) (J₁.map a) * indexRatio Q₁ Q₂) := by rw [hQ, one_mul]
    _ = (indexRatio J₁ J₂ * (indexRatio Q₂ Q₁ * indexRatio (J₂.map a) (J₁.map a))) *
          indexRatio Q₁ Q₂ ^ 2 := by ring
    _ = indexRatio Q₁ Q₂ ^ 2 := by rw [← hJ, hJJ, one_mul]

end Ratio

end Langlands.BushnellKutzko
