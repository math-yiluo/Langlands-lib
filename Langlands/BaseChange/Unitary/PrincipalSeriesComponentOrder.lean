import Langlands.BaseChange.Unitary.PrincipalSeriesInversePairs
import Mathlib.SetTheory.Cardinal.Order

/-! # Ordering local parameters compatibly with conjugation -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

/-- A component parameter records the value of the character on a supported pair of
rows of diagonal orders. The relation can be partial, for instance on a fixed component. -/
abbrev ComponentParameter (n : ℕ) := (Fin n → ℤ) → (Fin n → ℤ) → ℂˣ → Prop

namespace ComponentParameter

variable {n : ℕ}

/-- Permutations on conjugate components are related by reversal. -/
def mirror (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * p * Fin.revPerm

theorem mirror_apply (p : Equiv.Perm (Fin n)) (i : Fin n) : mirror p i = (p i.rev).rev := rfl

@[simp] theorem mirror_mirror (p : Equiv.Perm (Fin n)) : mirror (mirror p) = p := by
  ext i
  simp [mirror_apply]

@[simp] theorem mirror_one : mirror (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  simp [mirror_apply]

theorem mirror_mul (p q : Equiv.Perm (Fin n)) : mirror (p * q) = mirror p * mirror q := by
  ext i
  simp [mirror_apply]

theorem mirror_inv (p : Equiv.Perm (Fin n)) : mirror p⁻¹ = (mirror p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← mirror_mul, inv_mul_cancel, mirror_one]

def swap (a : ComponentParameter n) : ComponentParameter n := fun x y => a y x

def reorder (p : Equiv.Perm (Fin n)) (a : ComponentParameter n) : ComponentParameter n :=
  fun x y => a (x ∘ p) (y ∘ mirror p)

@[simp] theorem swap_swap (a : ComponentParameter n) : swap (swap a) = a := rfl

@[simp] theorem reorder_one (a : ComponentParameter n) : reorder 1 a = a := by
  unfold reorder
  rw [mirror_one]
  rfl

theorem reorder_mul (p q : Equiv.Perm (Fin n)) (a : ComponentParameter n) :
    reorder (p * q) a = reorder p (reorder q a) := by
  unfold reorder
  rw [mirror_mul]
  rfl

theorem swap_reorder (p : Equiv.Perm (Fin n)) (a : ComponentParameter n) :
    swap (reorder p a) = reorder (mirror p) (swap a) := by
  unfold swap reorder
  rw [mirror_mirror]

/-- A paired component has one scalar parameter and a tuple of ordinary parameters. -/
def paired (z : Fin n → ℂˣ) (l : ℂˣ) : ComponentParameter n := fun x y c =>
  ∃ b : ℤ, (∀ i, x i + y i.rev = b) ∧ c = l ^ b * ∏ i, z i ^ x i

theorem reorder_paired (p : Equiv.Perm (Fin n)) (z : Fin n → ℂˣ) (l : ℂˣ) :
    reorder p (paired z l) = paired (z ∘ (p⁻¹ : Equiv.Perm (Fin n))) l := by
  funext x y c
  unfold reorder paired
  apply propext
  refine exists_congr fun b => and_congr ?_ ?_
  · simp only [Function.comp_apply, mirror_apply, Fin.rev_rev]
    exact (p.surjective.forall (p := fun j => x j + y j.rev = b)).symm
  · have he := Equiv.prod_comp p (fun i => (z ∘ (p⁻¹ : Equiv.Perm _)) i ^ x i)
    simp at he
    exact iff_of_eq (congrArg (fun r => c = l ^ b * r) he)

theorem swap_paired (z : Fin n → ℂˣ) (l : ℂˣ) :
    swap (paired z l) = paired (fun i => (z i.rev)⁻¹) (l * ∏ i, z i) := by
  funext x y c
  unfold swap paired
  apply propext
  refine exists_congr fun b => ?_
  have he : (∀ i, y i + x i.rev = b) ↔ ∀ i, x i + y i.rev = b := by
    constructor <;> intro h i <;> simpa [add_comm] using h i.rev
  rw [he]
  apply and_congr_right
  intro h
  have hy (i : Fin n) : y i = b - x i.rev := by
    have := h i.rev
    rw [Fin.rev_rev] at this
    omega
  have hr : (∏ i, (z i.rev)⁻¹ ^ x i) = ∏ i, (z i)⁻¹ ^ x i.rev := by
    simpa using (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin n))
      (fun i => (z i.rev)⁻¹ ^ x i)).symm
  rw [hr, mul_zpow, mul_assoc, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  simp only [hy, zpow_sub, inv_zpow]

theorem paired_injective [NeZero n] {z t : Fin n → ℂˣ} {l m : ℂˣ}
    (he : paired z l = paired t m) : z = t ∧ l = m := by
  have eval (x : Fin n → ℤ) (b : ℤ) : l ^ b * ∏ i, z i ^ x i = m ^ b * ∏ i, t i ^ x i := by
    have hx : paired z l x (fun i => b - x i.rev) (l ^ b * ∏ i, z i ^ x i) :=
      ⟨b, fun i => by simp, rfl⟩
    rw [he] at hx
    obtain ⟨a, ha, he'⟩ := hx
    have hba : b = a := by simpa using ha 0
    rwa [← hba] at he'
  refine ⟨funext fun i => ?_, by simpa using eval 0 1⟩
  simpa [ite_pow, apply_ite, Finset.prod_ite_eq'] using eval (fun j => if i = j then 1 else 0) 0

/-- A paired parameter whose conjugate lies in the same permutation orbit has a
permutation translate fixed by conjugation. -/
theorem exists_swap_fixed_paired [NeZero n] (z : Fin n → ℂˣ) (l : ℂˣ)
    (p : Equiv.Perm (Fin n)) (hp : swap (paired z l) = reorder p (paired z l)) :
    ∃ q, swap (reorder q (paired z l)) = reorder q (paired z l) := by
  rw [swap_paired, reorder_paired] at hp
  obtain ⟨hz, hl⟩ := paired_injective hp
  have hprod : ∏ i, z i = 1 := mul_left_cancel (hl.trans (mul_one l).symm)
  have hinv (i : Fin n) : z ((p⁻¹ * Fin.revPerm : Equiv.Perm (Fin n)) i) = (z i)⁻¹ := by
    simpa using (congrFun hz i.rev).symm
  obtain ⟨q, hq⟩ := hasInversePairing_of_perm z (p⁻¹ * Fin.revPerm) hinv hprod
  refine ⟨q⁻¹, ?_⟩
  rw [reorder_paired, inv_inv, swap_paired, show (∏ i, (z ∘ q) i) = ∏ i, z i from Equiv.prod_comp q z, hprod, mul_one]
  congr 1
  funext i
  simp [hq]

/-- Choose in two-element orbits of the indexing involution. At fixed indices a
fixed choice is required. -/
private theorem choose_equivariant {W X : Type*} (b : W → W) (hb : Function.Involutive b)
    (s : X → X) (hs : Function.Involutive s) (A : W → Set X)
    (hne : ∀ w, (A w).Nonempty) (hmap : ∀ w x, x ∈ A w → s x ∈ A (b w))
    (hfix : ∀ w, b w = w → ∃ x ∈ A w, s x = x) :
    ∃ f : W → X, (∀ w, f w ∈ A w) ∧ ∀ w, f (b w) = s (f w) := by
  classical
  let : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
  have hex (w : W) : ∃ x ∈ A w, b w = w → s x = x := by
    by_cases h : b w = w
    · obtain ⟨x, hx, he⟩ := hfix w h
      exact ⟨x, hx, fun _ => he⟩
    exact ⟨_, (hne w).choose_spec, fun e => (h e).elim⟩
  choose a ha he using hex
  refine ⟨fun w => if w ≤ b w then a w else s (a (b w)), ?_, ?_⟩
  · intro w
    dsimp only
    split
    · exact ha _
    simpa only [hb w] using hmap (b w) _ (ha (b w))
  intro w
  dsimp only
  rw [hb w]
  rcases lt_trichotomy w (b w) with h | h | h
  · rw [ite_eq_right h.not_ge, ite_eq_left h.le]
  · rw [← h, ite_eq_left le_rfl]
    exact (he _ h.symm).symm
  · rw [ite_eq_left h.le, ite_eq_right h.not_ge, hs (a (b w))]

/-- The permitted reorderings use the permutations commuting with reversal on a fixed
component and all permutations on one side of a pair. -/
def choices {W : Type*} (b : W → W) (a : W → ComponentParameter n) (w : W) :
    Set (ComponentParameter n) :=
  {x | ∃ p, (b w = w → mirror p = p) ∧ reorder p (a w) = x}

variable {W : Type*} {b : W → W} {a : W → ComponentParameter n}

private theorem choices_swap (hb : Function.Involutive b) (ha : ∀ w, a (b w) = swap (a w))
    (w : W) : choices b a (b w) = swap '' choices b a w := by
  have hm (v : W) (x : ComponentParameter n) (hx : x ∈ choices b a v) :
      swap x ∈ choices b a (b v) := by
    obtain ⟨p, hp, rfl⟩ := hx
    refine ⟨mirror p, fun h => ?_, by rw [ha, swap_reorder]⟩
    rw [hb] at h
    rw [mirror_mirror, hp h.symm]
  ext x
  constructor
  · intro hx
    exact ⟨swap x, by simpa only [hb w] using hm (b w) x hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hm w y hy

/-- The set of possible parameters is constant along an automorphism carrying the
original parameters into their permitted permutation orbits. -/
theorem choices_eq {u v : W} (he : b u = u ↔ b v = v)
    (p : Equiv.Perm (Fin n)) (hp : b v = v → mirror p = p) (h : a u = reorder p (a v)) :
    choices b a u = choices b a v := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q * p, fun hv => by rw [mirror_mul, hq (he.mpr hv), hp hv], by rw [h, reorder_mul]⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q * p⁻¹, fun hu => ?_, ?_⟩
    · rw [mirror_mul, mirror_inv, hq (he.mp hu), hp (he.mp hu)]
    rw [h, ← reorder_mul, inv_mul_cancel_right]

/-- Choose compatible component orderings. Components with the same set of allowed
parameters receive the same parameter, and the permutations at partners are mirrors. -/
theorem exists_compatible [NeZero n] (hb : Function.Involutive b)
    (ha : ∀ w, a (b w) = swap (a w))
    (hpair : ∀ w, b w ≠ w → ∃ z l, a w = paired z l) :
    ∃ p : W → Equiv.Perm (Fin n), (∀ w, p (b w) = mirror (p w)) ∧
      ∀ u v, choices b a u = choices b a v → reorder (p u) (a u) = reorder (p v) (a v) := by
  let Y := Set.range (choices b a)
  let r (w : W) : Y := ⟨_, w, rfl⟩
  have hr : Function.Surjective r := by
    rintro ⟨_, w, rfl⟩
    exact ⟨w, rfl⟩
  let s : Y → Y := fun y => ⟨swap '' y.val, by
    obtain ⟨w, hw⟩ := y.property
    exact ⟨b w, by rw [choices_swap hb ha, hw]⟩⟩
  have hsr (w : W) : s (r w) = r (b w) := Subtype.ext (choices_swap hb ha w).symm
  have hs : Function.Involutive s := by
    intro y
    obtain ⟨w, rfl⟩ := hr y
    rw [hsr, hsr, hb]
  have hne (y : Y) : y.val.Nonempty := by
    obtain ⟨w, rfl⟩ := hr y
    exact ⟨a w, 1, fun _ => mirror_one, reorder_one _⟩
  have hfix (y : Y) (hy : s y = y) : ∃ x ∈ y.val, swap x = x := by
    obtain ⟨w, rfl⟩ := hr y
    by_cases he : b w = w
    · exact ⟨a w, ⟨1, fun _ => mirror_one, reorder_one _⟩, (ha w).symm.trans (congrArg a he)⟩
    have hx : swap (a w) ∈ (s (r w)).val := ⟨a w, ⟨1, fun _ => mirror_one, reorder_one _⟩, rfl⟩
    rw [hy] at hx
    obtain ⟨p, -, hp⟩ := (show swap (a w) ∈ choices b a w from hx)
    obtain ⟨z, l, hz⟩ := hpair w he
    rw [hz] at hp
    obtain ⟨q, hq⟩ := exists_swap_fixed_paired z l p hp.symm
    exact ⟨reorder q (a w), ⟨q, fun h => (he h).elim, rfl⟩, by rw [hz]; exact hq⟩
  obtain ⟨f, hf, he⟩ := choose_equivariant s hs swap (fun _ => rfl) Subtype.val hne
    (fun _ _ hx => ⟨_, hx, rfl⟩) hfix
  let P (w : W) := {p | reorder p (a w) = f (r w)}
  have hP (w : W) : (P w).Nonempty := by
    obtain ⟨p, -, hp⟩ := (show f (r w) ∈ choices b a w from hf (r w))
    exact ⟨p, hp⟩
  have hPm (w : W) (p) (hp : p ∈ P w) : mirror p ∈ P (b w) := by
    change reorder p (a w) = f (r w) at hp
    change reorder (mirror p) (a (b w)) = f (r (b w))
    rw [ha, ← swap_reorder, hp, ← he, hsr]
  have hPf (w : W) (hw : b w = w) : ∃ p ∈ P w, mirror p = p := by
    obtain ⟨p, h, hp⟩ := (show f (r w) ∈ choices b a w from hf (r w))
    exact ⟨p, hp, h hw⟩
  obtain ⟨p, hp, hmp⟩ := choose_equivariant b hb mirror mirror_mirror P hP hPm hPf
  exact ⟨p, hmp, fun u v huv => (hp u).trans
    ((congrArg f (show r u = r v from Subtype.ext huv)).trans (hp v).symm)⟩

end ComponentParameter

end Langlands.BaseChange.Unitary.PrincipalSeries
