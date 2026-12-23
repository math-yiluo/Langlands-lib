import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenCoordinates

/-! # Descent of the pinned matrix for the nonsplit real even orthogonal group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks SmoothModel ClassicalTits
open ClassicalTits.Even.Chart (mono mono_val N Q J Q_left Q_rev N_apply mul_N N_mul map_N
  coeff_swap swap_row wing_comm split_isometry)
open EvenOrthogonal.MatrixModel (mid mid' pairPerm pairPerm_mid pairPerm_mid' pairPerm_of_ne
  rev_mid swapMatrix)
open scoped _root_.Matrix

variable {m : ℕ} {a : Signed (m+1)} {L M : Levi .even (m+1)}

/-- Descent of the grading for the nonsplit Galois action. -/
def Descends (L : Levi .even (m+1)) : Prop :=
  L.galois = swapLast (m+1) ∧ L.galois.act L.level = L.level

theorem descends_of_standard (hg : L.galois = swapLast (m+1)) (hs : L.Standard) : Descends L :=
  ⟨hg, hs.2.2⟩

theorem labels_middle (h : Descends L) : labels L (mid m) = 0 ∧ labels L (mid' m) = 0 := by
  have hx := congrFun h.2 (Fin.last m)
  simp [h.1, swapLast, Signed.act] at hx
  have hz : L.level (Fin.last m) = 0 := by omega
  have hl : labels L (mid m) = 0 := by
    change -exponent .even L.level (left .even (Fin.last m)) = 0
    rw [exponent_left, hz, neg_zero]
  refine ⟨hl, ?_⟩
  rw [← rev_mid]
  exact (dual L (mid m)).trans (by rw [hl, neg_zero])

theorem nonsplitDual (h : Descends L) :
    ∀ i, labels L (evenPerm m false i) = -labels L i := by
  intro i
  change labels L (pairPerm m i) = _
  obtain ⟨hl, hr⟩ := labels_middle h
  by_cases hi : i = mid m
  · rw [hi, pairPerm_mid, hl, neg_zero]
  by_cases hi' : i = mid' m
  · rw [hi', pairPerm_mid', hr, neg_zero]
  rw [pairPerm_of_ne hi hi']
  exact dual L i

theorem fixes_last (hl : Descends L) (ht : Descends M) (h : L.Relative M a) :
    a.perm (Fin.last m) = Fin.last m := by
  by_contra he
  have ne : (a.perm (Fin.last m)).val ≠ m := fun e => he (Fin.ext e)
  have hx := congrFun (h.2.1 (fun _ => 1)) (a.perm (Fin.last m))
  cases e : a.flip (Fin.last m) <;> simp [hl.1, ht.1, swapLast, Signed.act, e, ne] at hx

private theorem scaling_comm (hp : a.perm (Fin.last m) = Fin.last m)
    (hf : a.flip (Fin.last m) = false) : N ℂ a * scaling m = scaling m * N ℂ a := by
  have h : Q a (mid m) = mid m := by
    change Q a (Even.Chart.L (Fin.last m)) = Even.Chart.L (Fin.last m)
    rw [Q_left, hf, hp]; rfl
  have h' : Q a (mid' m) = mid' m := by rw [← rev_mid, Q_rev, h]
  have he (i : J (m+1)) : Q a i = mid m ↔ i = mid m := by rw [← h, (Q a).injective.eq_iff, h]
  have he' (i : J (m+1)) : Q a i = mid' m ↔ i = mid' m := by rw [← h', (Q a).injective.eq_iff, h']
  ext x j
  obtain ⟨i,rfl⟩ := (Q a).surjective x
  rw [N_mul, mul_N, scaling_val]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, scale, he, he', mul_comm]
  · simp [hij, (Q a).injective.ne hij]

private theorem changeBasis_fixed (hp : a.perm (Fin.last m) = Fin.last m)
    (hf : a.flip (Fin.last m) = false) : changeBasis m (N ℝ a) = N ℂ a := by
  apply mul_left_cancel (a := basis m)
  rw [← intertwine, map_N, basis, ← mul_assoc, scaling_comm hp hf, mul_assoc,
    wing_comm hp hf, ← mul_assoc]

private def fixedTits (hp : a.perm (Fin.last m) = Fin.last m)
    (hf : a.flip (Fin.last m) = false) : evenO m false ℝ :=
  ⟨N ℝ a, (changeBasis_mem m _).mp (by
    rw [changeBasis_fixed hp hf]
    exact split_isometry ℂ a)⟩

private theorem unflip (a : Signed (m+1)) :
    swapMatrix m * N ℂ ((swapLast (m+1)).comp a) = N ℂ a := by
  have hr (j : J (m+1)) : Q ((swapLast (m+1)).comp a) j = Equiv.swap (mid m) (mid' m) (Q a j) :=
    (row_comp _ (k := .even) (a := a) (fun h => by cases h) j).trans (swap_row _)
  ext i j
  rw [mul_N, N_apply, hr, swapMatrix, monomial_apply, Equiv.swap_apply_self]
  erw [coeff_swap (F := ℂ) a j]
  by_cases h : Q a j = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- The actual real representative, using the plane reflection when the last sign changes. -/
def nonsplitTits (hp : a.perm (Fin.last m) = Fin.last m) : evenO m false ℝ :=
  if hf : a.flip (Fin.last m) = false then fixedTits hp hf
  else epsilon m false ℝ * fixedTits (a := (swapLast (m+1)).comp a) hp
    (by simp [Signed.comp, swapLast, hp, hf])

theorem read_nonsplitTits (hp : a.perm (Fin.last m) = Fin.last m) :
    read m (nonsplitTits hp) = mono ℂ a := by
  have fixed {b : Signed (m+1)} (h : b.perm (Fin.last m) = Fin.last m)
      (f : b.flip (Fin.last m) = false) : read m (fixedTits h f) = N ℂ b :=
    changeBasis_fixed h f
  unfold nonsplitTits
  split
  · exact fixed _ _
  · rw [map_mul, read_epsilon]
    erw [fixed (b := (swapLast (m+1)).comp a)]
    exact unflip a

theorem nonsplitReads (hl : Descends L) : Reads (read m) L
    (connectedLevi (s := false) (isPositive_ofStar_realMatrix _) (l := labels L)
      (nonsplitDual hl)) := by
  intro x
  obtain ⟨he, he'⟩ := labels_middle hl
  have hb := read_block m (l := labels L) (he.trans he'.symm) x
  refine Iff.trans ?_ (and_congr hb (read_det m x)).symm
  exact mem_connectedLevi (s := false) (l := labels L) (isPositive_ofStar_realMatrix _)
    (fun _ _ => rfl) (nonsplitDual hl) x

variable (hl : Descends L) (ht : Descends M) (h : L.Relative M a)

theorem nonsplit_based : Based (fun x => (read m x).val)
    (connectedLevi (s := false) (isPositive_ofStar_realMatrix _) (l := labels L) (nonsplitDual hl))
    (connectedLevi (s := false) (isPositive_ofStar_realMatrix _) (l := labels M) (nonsplitDual ht))
    (nonsplitTits (fixes_last hl ht h)) :=
  based (read m) (read_isometry m) (nonsplitReads hl) (nonsplitReads ht) h
    (read_nonsplitTits (fixes_last hl ht h))

/-- Smooth relative lift for the real nonsplit form, including both components. -/
def nonsplitLift (hl : Descends L) (ht : Descends M) (h : L.Relative M a) :
    WeylLift (orthogonalFlag m false ℝ (isPositive_ofStar_realMatrix _) (labels L) (nonsplitDual hl)).pair
      (orthogonalFlag m false ℝ (isPositive_ofStar_realMatrix _) (labels M) (nonsplitDual ht)).pair :=
  lift (s := false) (l := labels L) (t := labels M) (isPositive_ofStar_realMatrix _)
    (nonsplitDual hl) (nonsplitDual ht) (nonsplit_based hl ht h).1

theorem nonsplitLift_read :
    read m (nonsplitLift hl ht h).rep = mono ℂ a :=
  read_nonsplitTits (fixes_last hl ht h)

theorem nonsplitLift_pinned :
    Pinned (k := .even) a (read m (nonsplitLift hl ht h).rep).val := by
  rw [nonsplitLift_read]
  exact pinned_of_eq h.1 (mono_val (F := ℂ) a)

theorem nonsplitLift_outer (ha : outside .even a) :
    (nonsplitLift hl ht h).rep.val.val.det = -1 ∧ ∃ y : evenSO m false ℝ,
      (nonsplitLift hl ht h).rep = specialIncl m false ℝ y * epsilon m false ℝ ∧
      (read m (specialIncl m false ℝ y)).val = matrix .even ℂ (connectedPart .even a) ∧
      ∀ W : List (Simple .even (m+1)), Reduced (connectedPart .even a) W →
        (read m (specialIncl m false ℝ y)).val = (W.map (Simple.pinned ℂ)).prod :=
  right_component (read m) (read_epsilon m) (read_det m) (nonsplitLift_read hl ht h) ha

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift
