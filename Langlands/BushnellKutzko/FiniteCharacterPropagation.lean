import Langlands.BushnellKutzko.CharacterNormalizerSubgroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.RepresentationTheory.Basic

/-! # Character propagation over a finite group by averaging -/

noncomputable section

open scoped BigOperators commutatorElement

namespace Langlands.BushnellKutzko

universe uG uW

/-- The finite-group implication used in character propagation. Each element of `J`
outside `H` has a commutator detected by `ζ`, and every self-intertwiner of `ζ`
belongs to its normalizing subgroup `J`. A character matching `ζ` on the overlap
then occurs in any representation containing `ζ`. -/
def FiniteCharacterPropagationStatement : Prop :=
  ∀ (G : Type uG) [Group G] [Finite G] (W : Type uW) [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (H J K : Subgroup G) (ζ : H →* ℂˣ) (χ : K →* ℂˣ),
    J ≤ characterNormalizerSubgroup ζ → characterSelfIntertwining ζ ⊆ (J : Set G) →
    (∀ k ∈ J, k ∉ H → ∃ j ∈ J, ∃ h : ⁅j, k⁆ ∈ H, ζ ⟨_, h⟩ ≠ 1) →
    (∀ (k : K) (hk : (k : G) ∈ H), χ k = ζ ⟨_, hk⟩) →
    (∃ v : W, v ≠ 0 ∧ ∀ h : H, ρ h v = (ζ h : ℂ) • v) →
    ∃ v : W, v ≠ 0 ∧ ∀ k : K, ρ k v = (χ k : ℂ) • v

variable {G : Type uG} [Group G] {W : Type uW} [AddCommGroup W] [Module ℂ W]

local notation "A" => Module.End ℂ W

private def characterSum (ρ : Representation ℂ G W) {H : Subgroup G} [Fintype H]
    (ζ : H →* ℂˣ) : A :=
  ∑ h : H, (↑(ζ h)⁻¹ : ℂ) • ρ h

private theorem characterSum_mul_right (ρ : Representation ℂ G W) {H : Subgroup G}
    [Fintype H] (ζ : H →* ℂˣ) (h : H) :
    characterSum ρ ζ * ρ h = (ζ h : ℂ) • characterSum ρ ζ := by
  simp only [characterSum, Finset.sum_mul, smul_mul_assoc, ← map_mul, ← Subgroup.coe_mul, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight h)
  intro x
  change (↑(ζ x)⁻¹ : ℂ) • ρ ((x * h : H) : G) =
    (ζ h : ℂ) • (↑(ζ (x * h))⁻¹ : ℂ) • ρ ((x * h : H) : G)
  have hcoef : ζ h * (ζ (x * h))⁻¹ = (ζ x)⁻¹ := by rw [map_mul]; group
  rw [smul_smul, ← Units.val_mul, hcoef]

private theorem characterSum_mul_left (ρ : Representation ℂ G W) {H : Subgroup G}
    [Fintype H] (ζ : H →* ℂˣ) (h : H) :
    ρ h * characterSum ρ ζ = (ζ h : ℂ) • characterSum ρ ζ := by
  simp only [characterSum, Finset.mul_sum, mul_smul_comm, ← map_mul, ← Subgroup.coe_mul, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro x
  change (↑(ζ x)⁻¹ : ℂ) • ρ ((h * x : H) : G) =
    (ζ h : ℂ) • (↑(ζ (h * x))⁻¹ : ℂ) • ρ ((h * x : H) : G)
  have hcoef : ζ h * (ζ (h * x))⁻¹ = (ζ x)⁻¹ := by rw [map_mul, mul_comm (ζ h)]; group
  rw [smul_smul, ← Units.val_mul, hcoef]

private theorem characterSum_commute (ρ : Representation ℂ G W) {H : Subgroup G}
    [Fintype H] (ζ : H →* ℂˣ) {g : G} (hg : g ∈ characterNormalizerSubgroup ζ) :
    Commute (ρ g) (characterSum ρ ζ) := by
  let Q := characterSum ρ ζ
  have hconj : ρ g * Q * ρ g⁻¹ = Q := by
    let e : H ≃ H :=
      { toFun := fun h => ⟨_, (Subgroup.mem_normalizer_iff.mp hg.1 _).mp h.prop⟩
        invFun := fun h => ⟨_, (Subgroup.mem_normalizer_iff.mp
          ((characterNormalizerSubgroup ζ).inv_mem hg).1 _).mp h.prop⟩
        left_inv := fun h => Subtype.ext (by change g⁻¹ * (g * (h : G) * g⁻¹) * (g⁻¹)⁻¹ = h; group)
        right_inv := fun h => Subtype.ext (by change g * (g⁻¹ * (h : G) * (g⁻¹)⁻¹) * g⁻¹ = h; group) }
    simp only [Q, characterSum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul]
    apply Fintype.sum_equiv e
    intro h
    have he : ζ (e h) = ζ h := hg.2 h (e h).prop
    rw [he]
    rfl
  change ρ g * Q = Q * ρ g
  calc
    ρ g * Q = (ρ g * Q * ρ g⁻¹) * ρ g := by simp [mul_assoc, ← map_mul]
    _ = Q * ρ g := by rw [hconj]

private theorem eq_zero_of_smul_eq {X : A} {a b : ℂ} (hne : a ≠ b) (h : a • X = b • X) :
    X = 0 :=
  (smul_eq_zero.mp (show (a - b) • X = 0 by rw [sub_smul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

private theorem characterSum_sandwich_eq_zero (ρ : Representation ℂ G W) {H : Subgroup G}
    [Fintype H] (ζ : H →* ℂˣ) {g : G} (hg : g ∉ characterSelfIntertwining ζ) :
    characterSum ρ ζ * ρ g * characterSum ρ ζ = 0 := by
  classical
  obtain ⟨h, hh, hne⟩ : ∃ (h : H) (hh : g * (h : G) * g⁻¹ ∈ H), ζ ⟨_, hh⟩ ≠ ζ h := by
    by_contra! he
    exact hg he
  let t : H := ⟨_, hh⟩
  let P := characterSum ρ ζ
  have ht : (t : G) * g = g * (h : G) := by dsimp [t]; group
  have hleft : P * ρ (t : G) = (ζ t : ℂ) • P := characterSum_mul_right ρ ζ t
  have hright : ρ (h : G) * P = (ζ h : ℂ) • P := characterSum_mul_left ρ ζ h
  refine eq_zero_of_smul_eq (fun he => hne (Units.ext he)) ?_
  calc
    (ζ t : ℂ) • (P * ρ g * P) = P * ρ ((t : G) * g) * P := by
      rw [map_mul, ← mul_assoc P, hleft, smul_mul_assoc, smul_mul_assoc]
    _ = P * ρ (g * (h : G)) * P := by rw [ht]
    _ = P * ρ g * ((ζ h : ℂ) • P) := by
      rw [← hright]
      simp only [map_mul, mul_assoc]
    _ = (ζ h : ℂ) • (P * ρ g * P) := mul_smul_comm _ _ _

private def conjugationSum (ρ : Representation ℂ G W) (J : Subgroup G) [Fintype J] :
    A →ₗ[ℂ] A :=
  ∑ j : J, (LinearMap.mulRight ℂ (ρ (j : G)⁻¹)).comp (LinearMap.mulLeft ℂ (ρ (j : G)))

private theorem conjugationSum_apply (ρ : Representation ℂ G W) (J : Subgroup G) [Fintype J]
    (X : A) : conjugationSum ρ J X = ∑ j : J, ρ (j : G) * X * ρ (j : G)⁻¹ := by
  simp only [conjugationSum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

private theorem conjugationSum_eq_zero_of_ne_one (ρ : Representation ℂ G W) (J : Subgroup G)
    [Fintype J] {X : A} (j : J) {c : ℂ} (hc : c ≠ 1)
    (h : ρ (j : G) * X * ρ (j : G)⁻¹ = c • X) : conjugationSum ρ J X = 0 := by
  refine eq_zero_of_smul_eq (a := (1 : ℂ)) (b := c) hc.symm ?_
  rw [one_smul, ← map_smul, conjugationSum_apply, conjugationSum_apply, ← h]
  refine (Fintype.sum_equiv (Equiv.mulRight j) _ _ ?_).symm
  intro i
  change ρ (i : G) * (ρ (j : G) * X * ρ (j : G)⁻¹) * ρ (i : G)⁻¹ =
    ρ ((i : G) * (j : G)) * X * ρ ((i : G) * (j : G))⁻¹
  simp only [map_mul, mul_inv_rev, mul_assoc]

set_option maxHeartbeats 850000 in
theorem finiteCharacterPropagation : FiniteCharacterPropagationStatement.{uG, uW} := by
  intro G _ _ W _ _ ρ H J K ζ χ hJN hI hsep hagree hv
  classical
  let := Fintype.ofFinite H
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  obtain ⟨v, hv0, hvζ⟩ := hv
  let P := characterSum ρ ζ
  let D := conjugationSum ρ J
  by_contra hno
  have hχzero : characterSum ρ χ = 0 := by
    ext w
    by_contra hw
    exact hno ⟨characterSum ρ χ w, by simpa only [LinearMap.zero_apply] using hw, fun k => by
      simpa only [Module.End.mul_apply, LinearMap.smul_apply] using
        congrArg (fun T : Module.End ℂ W => T w) (characterSum_mul_left ρ χ k)⟩
  have hcomm (j : J) : Commute (ρ (j : G)) P := characterSum_commute ρ ζ (hJN j.2)
  have hconj (j : J) (g : G) :
      ρ (j : G) * (P * ρ g * P) * ρ (j : G)⁻¹ = P * ρ ((j : G) * g * (j : G)⁻¹) * P := by
    calc
      _ = (ρ (j : G) * P) * ρ g * (P * ρ (j : G)⁻¹) := by simp only [mul_assoc]
      _ = (P * ρ (j : G)) * ρ g * (ρ (j : G)⁻¹ * P) := by
        have hi : P * ρ (j : G)⁻¹ = ρ (j : G)⁻¹ * P := (hcomm j⁻¹).eq.symm
        rw [(hcomm j).eq, hi]
      _ = _ := by simp only [map_mul, mul_assoc]
  have hDPP : D (P * P) = Fintype.card J • (P * P) := by
    have he (j : J) : ρ (j : G) * (P * P) * ρ (j : G)⁻¹ = P * P := by
      simpa using hconj j 1
    rw [conjugationSum_apply]
    simp_rw [he, Finset.sum_const, Finset.card_univ]
  have hcalc : D (P * characterSum ρ χ * P) =
      ∑ k : K, if (k : G) ∈ H then Fintype.card J • (P * P) else 0 := by
    change D (P * (∑ k : K, (↑(χ k)⁻¹ : ℂ) • ρ k) * P) = _
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_smul_comm, smul_mul_assoc, map_smul]
    by_cases hk : (k : G) ∈ H
    · let h : H := ⟨k, hk⟩
      have hP : P * ρ (k : G) = (ζ h : ℂ) • P := characterSum_mul_right ρ ζ h
      rw [ite_eq_left hk, hP, smul_mul_assoc, map_smul, smul_smul, ← Units.val_mul, hagree k hk]
      rw [inv_mul_cancel, Units.val_one, one_smul, hDPP]
    · rw [ite_eq_right hk]
      have hDk : D (P * ρ (k : G) * P) = 0 := by
        by_cases hkI : (k : G) ∈ characterSelfIntertwining ζ
        · obtain ⟨j, hj, h, hζ⟩ := hsep (k : G) (hI hkI) hk
          let j' : J := ⟨j, hj⟩
          let x : H := ⟨_, h⟩
          have hx : j * (k : G) * j⁻¹ = (x : G) * (k : G) := by
            simp only [x, commutatorElement_def]
            group
          have hPx : P * ρ (x : G) = (ζ x : ℂ) • P := characterSum_mul_right ρ ζ x
          have ht : ρ (j' : G) * (P * ρ (k : G) * P) * ρ (j' : G)⁻¹ =
              (ζ x : ℂ) • (P * ρ (k : G) * P) := by
            rw [hconj]
            change P * ρ (j * (k : G) * j⁻¹) * P = _
            rw [hx, map_mul, ← mul_assoc, hPx, smul_mul_assoc, smul_mul_assoc]
          exact conjugationSum_eq_zero_of_ne_one ρ J j' (fun e => hζ (Units.ext e)) ht
        · rw [characterSum_sandwich_eq_zero ρ ζ hkI, map_zero]
      rw [hDk, smul_zero]
  rw [hχzero, mul_zero, zero_mul, map_zero, ← Finset.sum_filter, Finset.sum_const] at hcalc
  have hcard : (Finset.univ.filter (fun k : K => (k : G) ∈ H)).card ≠ 0 := by
    exact Finset.card_ne_zero_of_mem (a := (1 : K)) (by simp)
  have hcardJ : Fintype.card J ≠ 0 := Fintype.card_ne_zero
  have hcardH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card H ≠ 0)
  have hPv : P v = (Fintype.card H : ℂ) • v := by
    simp only [P, characterSum, LinearMap.sum_apply, LinearMap.smul_apply, hvζ, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have hPPv : (P * P) v ≠ 0 := by
    change P (P v) ≠ 0
    rw [hPv, map_smul, hPv]
    exact smul_ne_zero hcardH (smul_ne_zero hcardH hv0)
  have hzero := congrArg (fun T : Module.End ℂ W => T v) hcalc.symm
  simp only [← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_apply, LinearMap.zero_apply] at hzero
  exact (smul_ne_zero (by exact_mod_cast hcard : ((Finset.univ.filter (fun k : K => (k : G) ∈ H)).card : ℂ) ≠ 0)
    (smul_ne_zero (by exact_mod_cast hcardJ : (Fintype.card J : ℂ) ≠ 0) hPPv)) hzero

end Langlands.BushnellKutzko
