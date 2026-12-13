import Langlands.BaseChange.Unitary.SimilitudeIwahoriBlocks
import Langlands.BaseChange.Unitary.IwahoriTwoCell

/-! # The affine endpoint reflection -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear Matrix
open scoped Classical

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The permutation interchanges the endpoints in the chosen factor orbit. -/
def affineIwahoriPerm (w : C.unitary.W) (p : Fin n) (v : C.unitary.W) : Equiv.Perm (Fin n) :=
  if v = w ∨ v = C.unitary.bar w then Equiv.swap p p.rev else 1

/-- The two columns of the affine swap have exponents `1` and `-1`. -/
def affineIwahoriExponent (w : C.unitary.W) (p : Fin n) (v : C.unitary.W) (i : Fin n) : ℤ :=
  if v = w ∨ v = C.unitary.bar w then (if i = p then 1 else if i = p.rev then -1 else 0)
  else 0

private theorem bar_mem_affineOrbit (w v : C.unitary.W) :
    (C.unitary.bar v = w ∨ C.unitary.bar v = C.unitary.bar w) ↔
      (v = w ∨ v = C.unitary.bar w) := by
  have h₁ : C.unitary.bar v = w ↔ v = C.unitary.bar w := by
    constructor
    · intro h
      rw [← h, C.unitary.bar_involutive]
    · intro h
      rw [h, C.unitary.bar_involutive]
  have h₂ := C.unitary.bar_involutive.injective.eq_iff (a := v) (b := w)
  rw [h₁, h₂, or_comm]

theorem isMirrorFamily_affineIwahoriPerm (w : C.unitary.W) (p : Fin n) :
    C.IsMirrorFamily (C.affineIwahoriPerm w p) := by
  intro v i
  simp only [affineIwahoriPerm, C.bar_mem_affineOrbit]
  by_cases hv : v = w ∨ v = C.unitary.bar w
  · simp only [ite_eq_left hv, rev_swap_rev, Fin.rev_rev, Equiv.swap_comm p.rev p]
  · simp [hv]

theorem isMirrorExponent_affineIwahoriExponent (w : C.unitary.W) {p : Fin n} (hp : p ≠ p.rev) :
    C.IsMirrorExponent (C.affineIwahoriExponent w p) := by
  intro v i
  simp only [affineIwahoriExponent, C.bar_mem_affineOrbit]
  by_cases hv : v = w ∨ v = C.unitary.bar w
  · by_cases hi : i = p
    · subst i
      simp [hv, hp.symm]
    · by_cases hi' : i = p.rev
      · subst i
        simp [hv, hp.symm]
      · have hir : i.rev ≠ p := fun h => hi' (Fin.rev_eq_iff.mp h)
        have hir' : i.rev ≠ p.rev := fun h => hi (Fin.rev_injective h)
        simp [hv, hi, hi', hir, hir']
  · simp [hv]

/-- The affine reflection is represented by the scaled swap on the two endpoints. -/
def affineIwahoriReflection (π : Sˣ) (w : C.unitary.W) {p : Fin n} (hp : p < p.rev) : C.G :=
  C.monomialElement π (C.isMirrorFamily_affineIwahoriPerm w p)
    (C.isMirrorExponent_affineIwahoriExponent w hp.ne)

theorem toPi_affineIwahoriReflection (π : Sˣ) (w : C.unitary.W) {p : Fin n} (hp : p < p.rev) :
    C.toPi (C.affineIwahoriReflection π w hp) =
      C.monomialPi π (C.affineIwahoriPerm w p) (C.affineIwahoriExponent w p) :=
  C.toPi_monomialElement _ _ _

theorem affineIwahoriReflection_mem_monomialSubgroup (π : Sˣ) (w : C.unitary.W) {p : Fin n}
    (hp : p < p.rev) : C.affineIwahoriReflection π w hp ∈ C.monomialSubgroup π :=
  ⟨_, _, C.isMirrorFamily_affineIwahoriPerm w p, C.isMirrorExponent_affineIwahoriExponent w hp.ne,
    C.toPi_affineIwahoriReflection π w hp⟩

theorem twistPi_toPi_affineIwahoriReflection (π : Sˣ) (w : C.unitary.W) {p : Fin n}
    (hp : p < p.rev) :
    C.twistPi (C.toPi (C.affineIwahoriReflection π w hp)) =
      C.toPi (C.affineIwahoriReflection π w hp) := by
  rw [C.toPi_affineIwahoriReflection]
  exact C.twistPi_monomialPi π (C.isMirrorFamily_affineIwahoriPerm w p)
    (C.isMirrorExponent_affineIwahoriExponent w hp.ne)

theorem affineIwahoriReflection_mul_self [IsTopologicalRing S] [T2Space S] [NeZero n]
    (π : Sˣ) (w : C.unitary.W) {p : Fin n} (hp : p < p.rev) :
    C.affineIwahoriReflection π w hp * C.affineIwahoriReflection π w hp = 1 := by
  apply C.toPi_injective
  rw [map_mul, C.toPi_affineIwahoriReflection, C.monomialPi_mul, map_one]
  have hq : C.affineIwahoriPerm w p * C.affineIwahoriPerm w p = 1 := by
    funext v
    by_cases hv : v = w ∨ v = C.unitary.bar w <;> simp [affineIwahoriPerm, hv]
  have he : (fun v i =>
      C.affineIwahoriExponent w p v (C.affineIwahoriPerm w p v i) +
        C.affineIwahoriExponent w p v i) = 0 := by
    funext v i
    by_cases hv : v = w ∨ v = C.unitary.bar w
    · by_cases hi : i = p
      · subst i
        simp [affineIwahoriPerm, affineIwahoriExponent, hv, hp.ne']
      · by_cases hi' : i = p.rev
        · subst i
          simp [affineIwahoriPerm, affineIwahoriExponent, hv, hp.ne']
        · simp [affineIwahoriPerm, affineIwahoriExponent, hv, hi, hi',
            Equiv.swap_apply_of_ne_of_ne]
    · simp [affineIwahoriExponent, hv]
  rw [hq, he, C.monomialPi_one]

theorem affineIwahoriReflection_inv [IsTopologicalRing S] [T2Space S] [NeZero n]
    (π : Sˣ) (w : C.unitary.W) {p : Fin n} (hp : p < p.rev) :
    (C.affineIwahoriReflection π w hp)⁻¹ = C.affineIwahoriReflection π w hp :=
  (inv_eq_of_mul_eq_one_right (C.affineIwahoriReflection_mul_self π w hp))

theorem toPi_affineIwahoriReflection_selected (π : Sˣ) (w : C.unitary.W) {p : Fin n}
    (hp : p < p.rev) {v : C.unitary.W} (hv : v = w ∨ v = C.unitary.bar w) :
    C.toPi (C.affineIwahoriReflection π w hp) v =
      blockEmbed (pairEmbedding p p.rev hp.ne) (affineSwapTwo (C.componentUnit π v)) := by
  let ι := pairEmbedding p p.rev hp.ne
  apply Units.ext
  ext i j
  rw [C.toPi_affineIwahoriReflection, C.monomialPi_entry]
  simp only [affineIwahoriPerm, affineIwahoriExponent, ite_eq_left hv]
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨b, rfl⟩ := hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      change _ = (blockEmbed ι _).val (ι a) (ι b)
      rw [blockEmbed_apply_range, affineSwapTwo_val]
      fin_cases a <;> fin_cases b <;>
        simp [ι, hp.ne, hp.ne', Equiv.swap_apply_left, Equiv.swap_apply_right]
    · have hswap : Equiv.swap p p.rev (ι b) ∈ Set.range ι := by
        fin_cases b
        · exact ⟨1, by simp [ι]⟩
        · exact ⟨0, by simp [ι]⟩
      have hneq : i ≠ Equiv.swap p p.rev (ι b) := fun h => hi (h ▸ hswap)
      have hneq' : i ≠ ι b := fun h => hi ⟨b, h.symm⟩
      rw [ite_eq_right hneq, blockEmbed_apply_left _ _ hi, Matrix.one_apply_ne hneq']
  · have h₁ : j ≠ p := fun h => hj ⟨0, h.symm⟩
    have h₂ : j ≠ p.rev := fun h => hj ⟨1, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, ite_eq_right h₁, ite_eq_right h₂, zpow_zero,
      blockEmbed_apply_right _ _ _ hj, Matrix.one_apply]
    rfl

theorem toPi_affineIwahoriReflection_off (π : Sˣ) (w : C.unitary.W) {p : Fin n}
    (hp : p < p.rev) {v : C.unitary.W} (hv : ¬ (v = w ∨ v = C.unitary.bar w)) :
    C.toPi (C.affineIwahoriReflection π w hp) v = 1 := by
  apply Units.ext
  ext i j
  rw [C.toPi_affineIwahoriReflection, C.monomialPi_entry]
  simp [affineIwahoriPerm, affineIwahoriExponent, hv, Matrix.one_apply]

/-- Away from the two endpoint entries, the affine reflection preserves the
Iwahori entry order. The order required at the lower endpoint becomes two. -/
theorem monomialOrder_affineIwahori (w : C.unitary.W) {p : Fin n} (hp : p < p.rev)
    (hfirst : ∀ i, p ≤ i) (v : C.unitary.W) (i j : Fin n) :
    C.monomialOrder (C.affineIwahoriPerm w p) (C.affineIwahoriExponent w p) v i j =
      if v = w ∨ v = C.unitary.bar w then
        (if i = p.rev ∧ j = p then 2 else if i = p ∧ j = p.rev then -1 else iwahoriOrder i j)
      else iwahoriOrder i j := by
  unfold monomialOrder
  by_cases hv : v = w ∨ v = C.unitary.bar w
  · have hbetween (a : Fin n) (h₁ : a ≠ p) (h₂ : a ≠ p.rev) : p < a ∧ a < p.rev := by
      have hne : p ≠ a.rev := fun h => h₂ (Fin.rev_eq_iff.mp h.symm)
      have hlt : p < a.rev := lt_of_le_of_ne (hfirst a.rev) hne
      exact ⟨lt_of_le_of_ne (hfirst a) h₁.symm, by simpa using Fin.rev_lt_rev.mpr hlt⟩
    simp only [affineIwahoriPerm, affineIwahoriExponent, ite_eq_left hv]
    rcases eq_or_ne i p with hi | hi
    · subst i
      rcases eq_or_ne j p with hj | hj
      · subst j
        simp [hp.ne, iwahoriOrder]
      · rcases eq_or_ne j p.rev with rfl | hj'
        · simp [hp.ne', hp, iwahoriOrder]
        · obtain ⟨hl, hr⟩ := hbetween j hj hj'
          simp [hp.ne, hj, hj', hl.not_gt, hr,
            Equiv.swap_apply_of_ne_of_ne, iwahoriOrder]
    · rcases eq_or_ne i p.rev with rfl | hi'
      · rcases eq_or_ne j p with rfl | hj
        · simp [hp.ne', hp.not_gt, iwahoriOrder]
        · rcases eq_or_ne j p.rev with rfl | hj'
          · simp [hp.ne', iwahoriOrder]
          · obtain ⟨hl, hr⟩ := hbetween j hj hj'
            simp [hp.ne', hj, hj', hl.not_gt, hr, iwahoriOrder,
              Equiv.swap_apply_of_ne_of_ne]
      · obtain ⟨hl, hr⟩ := hbetween i hi hi'
        rcases eq_or_ne j p with rfl | hj
        · simp [hi, hi', hl, hr.not_gt, Equiv.swap_apply_of_ne_of_ne,
            iwahoriOrder]
        · rcases eq_or_ne j p.rev with rfl | hj'
          · simp [hi, hi', hl, hr.not_gt, hp.ne',
              Equiv.swap_apply_of_ne_of_ne, iwahoriOrder]
          · simp [hi, hi', hj, hj', Equiv.swap_apply_of_ne_of_ne]
  · simp [affineIwahoriPerm, affineIwahoriExponent, hv]

end Langlands.BaseChange.Unitary.SimilitudeModel
