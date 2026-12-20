import Langlands.Endoscopy.CoTempered.MixedEndpoint

/-! # Detecting the inner tempered label by the mixed head -/

namespace Langlands.Endoscopy.CoTempered
open scoped Classical

namespace MixedEndpoint
variable {U : Type*}

private theorem atom_le {j : U} {z : U →₀ ℕ} : atom j ≤ z ↔ z j ≠ 0 :=
  Finsupp.single_le_iff.trans Nat.one_le_iff_ne_zero

private theorem map_mono (M : Module.End ℕ (U →₀ ℕ)) : Monotone M := by
  intro x y h
  obtain ⟨z, rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact fun _ => Nat.le_add_right _ _

namespace Row
variable {F A L R B : Module.End ℕ (U →₀ ℕ)} {temp : U → Prop} {σ T v : U}
    (D : Row F A L R B temp σ T v)

/-- Commuting the two inductions places the non-tempered head in `A[T]`. -/
private theorem head_le : atom D.head ≤ A (atom T) := by
  obtain ⟨C, hC, _, _⟩ := D.others
  obtain ⟨C₀, h₀, ht⟩ := D.residual
  have h : atom D.head ≤ L (atom v) := by
    rw [hC]
    exact fun _ => Nat.le_add_right _ _
  have h' := h.trans (map_mono L (atom_le.mpr D.inRow))
  rw [D.commute, h₀, map_add, atom_le, Finsupp.add_apply] at h'
  have hz : A C₀ D.head = 0 := by
    by_contra hn
    exact D.positive (ht _ hn)
  rw [hz, add_zero] at h'
  exact atom_le.mpr h'

/-- The second derivative on the entire induction comes from one copy of the head. -/
private theorem head_second : (F ^ 2) (atom D.head) = (F ^ 2) (A (atom T)) := by
  have hA : (F ^ 2) (A (atom T)) = B (atom T) + B (atom T) := by
    rw [sq, Module.End.mul_apply, D.pair.full, D.reduced, map_zero, zero_add]
    change F ((L + R) (atom T)) = _
    rw [D.pair.once, D.reduced, map_zero, zero_add, two_smul]
  have hL : (F ^ 2) (L (atom v)) = B (atom T) + B (atom T) := by
    rw [sq, Module.End.mul_apply, D.pair.left, D.previous, map_add, D.pair.left,
      D.pair.inner, D.reduced, D.previous, map_zero, zero_add]
  have h3 : (F ^ 3) (L (atom v)) = 0 := by
    rw [pow_succ' F 2, Module.End.mul_apply, hL, map_add, D.pair.inner, D.reduced,
      map_zero, add_zero]
  obtain ⟨C, hC, _, htemp⟩ := D.others
  rw [hC, map_add, Finsupp.add_eq_zero_iff] at h3
  rw [hC, map_add] at hL
  have hz : (F ^ 2) C = 0 := by
    ext j
    rw [Finsupp.zero_apply]
    by_contra hj
    have hb : B (atom T) j ≠ 0 := by
      intro he
      have hc := DFunLike.congr_fun hL j
      rw [Finsupp.add_apply, Finsupp.add_apply, he, add_zero, Nat.add_eq_zero_iff] at hc
      exact hj hc.2
    exact D.inner j hb (htemp h3.2 j hj)
  rw [hz, add_zero] at hL
  exact hL.trans hA.symm

/-- A submultiset missing the head fits beside it, so its second derivative vanishes. -/
private theorem detect {z : U →₀ ℕ} (hz : z ≤ A (atom T)) (hne : (F ^ 2) z ≠ 0) :
    atom D.head ≤ z := by
  rw [atom_le]
  intro hzero
  have hsum : atom D.head + z ≤ A (atom T) := by
    intro j
    rw [Finsupp.add_apply]
    by_cases hj : j = D.head
    · subst j
      rw [hzero, add_zero]
      exact D.head_le _
    · rw [atom, Finsupp.single_eq_of_ne hj, zero_add]
      exact hz j
  have h := map_mono (F ^ 2) hsum
  rw [map_add, D.head_second] at h
  apply hne
  ext j
  have hj := h j
  rw [Finsupp.add_apply] at hj
  rw [Finsupp.zero_apply]
  omega

end Row
end MixedEndpoint

open MixedEndpoint

/-- A marked Jacquet occurrence determines the endpoint of the inner chain. -/
theorem mixedEndpoint : MixedEndpointStatement := by
  intro W S U ι temp b n d F A L R B G P σ T v η τ _ _ _ hrow H hτ hη hT hne
  obtain ⟨D⟩ := hrow
  have hz : P (atom η) ≤ A (atom T) := by
    rw [← H.mixed]
    exact map_mono P (atom_le.mpr hT)
  have hh := (D.detect hz hne).trans (map_mono P (atom_le.mpr hη))
  rw [H.commute τ hτ, H.lower τ hτ, atom_le] at hh
  have ht := map_mono P (atom_le.mpr hτ)
  rw [H.base, H.lower τ hτ] at ht
  cases hc : S.chain b n ((n - d) / 2) τ with
  | none => simp [hc] at hh
  | some τ' =>
    rw [hc, Option.elim] at hh ht
    have hmem := atom_le.mp ht
    have hv := D.unique _ hmem hh
    refine ⟨τ', rfl, hv, (H.full τ' hmem).mp ?_⟩
    rw [hv, sq, Module.End.mul_apply, D.previous, D.reduced]

end Langlands.Endoscopy.CoTempered
