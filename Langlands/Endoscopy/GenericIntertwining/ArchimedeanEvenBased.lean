import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBased
import Langlands.Endoscopy.Classical.TitsEvenBasedProof
import Langlands.Endoscopy.Classical.TitsEvenActionMatrix

/-! # Based Levi transport in split coordinates of type D -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift

open SelfDualBlocks SmoothModel ClassicalTits
open ClassicalTits.Even.Chart (I P Q_rev mono mono_val)
open ClassicalTits.Even.BasedTransport (rev_exp perm_exp coroot_of_pair ordered upper_of_off_rev)
open scoped _root_.Matrix

variable {n : ℕ} {L M : Levi .even n} {a : Signed n}
  {K : Type*} [RCLike K] {X Y : Square .even n K}

/-- Increasing labels are negatives of the diagonal exponents of the grading. -/
def labels (L : Levi .even n) (i : I n) : ℤ := -exponent .even L.level i

theorem dual (L : Levi .even n) : IsSelfDual (labels L) := by
  intro i
  rw [labels, labels, rev_exp]

theorem relative_inverse (h : L.Relative M a) : M.Relative L a.inverse := by
  refine ⟨BC.Transporter.valid (by decide) _, fun x => ?_, ?_⟩
  · apply Coroot.act_injective a
    rw [h.2.1, Signed.act_inverse_act, Signed.act_inverse_act]
  · rw [← h.2.2, Finset.image_image]
    simp only [Function.comp_def, BC.Transporter.inv_act, Finset.image_id']

private theorem off_rev_lt (h : L.Relative M a) {i j : I n} (hi : i < j) (hn : i.rev ≠ j)
    (he : labels L i = labels L j) : labels M (P a i) = labels M (P a j) := by
  obtain ⟨r, hr, ht⟩ := coroot_of_pair hi hn
  simp only [labels, neg_inj] at he ⊢
  have hx : r ∈ L.pos := Finset.mem_filter.mpr ⟨hr, by rw [ht, he, sub_self]⟩
  have hy := (Finset.mem_filter.mp (h.act_mem_pos_iff.mpr hx)).2
  rw [BC.Transporter.dot_act, ht, sub_eq_zero] at hy
  exact (perm_exp a M.level i).trans (hy.trans (perm_exp a M.level j).symm)

theorem off_rev (h : L.Relative M a) {i j : I n} (hn : i.rev ≠ j)
    (he : labels L i = labels L j) : labels M (P a i) = labels M (P a j) := by
  rcases lt_trichotomy i j with hi | rfl | hi
  · exact off_rev_lt h hi hn he
  · rfl
  · exact (off_rev_lt h hi (fun e => hn (by rw [← e, Fin.rev_rev])) he.symm).symm

/-- On special orthogonal points the omitted opposite pair is harmless, even for a
residual split plane where the equality of the two labels need not be transported. -/
theorem on_support (h : L.Relative M a) (ho : SplitIsometry X) (hd : X.det = 1)
    (hb : IsBlockDiagonal (labels L) X) {i j : I n} (hx : X i j ≠ 0) :
    labels M (P a i) = labels M (P a j) := by
  have he : labels L i = labels L j := not_ne_iff.mp fun e => hx (hb _ _ e)
  by_cases hn : i.rev = j
  · subst j
    have h0 : labels L i = 0 := by rw [dual L i] at he; omega
    by_cases hk : ∀ k, labels L k = 0 → k = i ∨ k = i.rev
    · by_cases hi : i = i.rev
      · rw [← hi]
      let D : ResidualPlane (labels L) := ⟨dual L, i, hi, h0, hk⟩
      exact False.elim (hx (((D.preservesAxes_iff_det ho hb).mpr hd).1))
    push Not at hk
    obtain ⟨k,hk,hi,hj⟩ := hk
    exact (off_rev h hj.symm (h0.trans hk.symm)).trans
      (off_rev h (Fin.rev_injective.ne hi) ((hk.trans h0.symm).trans he))
  exact off_rev h hn he

theorem block (h : L.Relative M a) (hx : SplitIsometry X) (hy : SplitIsometry Y)
    (hd : X.det = 1) (hd' : Y.det = 1)
    (hz : ∀ i j, Y (P a i) (P a j) = 0 ↔ X i j = 0) :
    IsBlockDiagonal (labels M) Y ↔ IsBlockDiagonal (labels L) X := by
  constructor
  · intro hb i j hn
    apply (hz i j).mp
    by_contra he
    have hh := on_support (relative_inverse h) hy hd' hb he
    change labels L ((P a).symm (P a i)) = labels L ((P a).symm (P a j)) at hh
    exact hn (by simpa only [Equiv.symm_apply_apply] using hh)
  · intro hb i j hn
    obtain ⟨i,rfl⟩ := (P a).surjective i
    obtain ⟨j,rfl⟩ := (P a).surjective j
    apply (hz i j).mpr
    by_contra he
    exact hn (on_support h hx hd hb he)

private theorem isotropic (hx : SplitIsometry X) (i : I n) : ∑ j, X j.rev i * X j i = 0 := by
  have hn : i ≠ i.rev := by
    intro e
    have he := congrArg Fin.val e
    have : i.val < 2 * n := i.isLt
    rw [Fin.val_rev] at he
    simp only [Kind.dim] at he
    omega
  exact (hx i i).trans (ite_eq_right hn)

private theorem diag_ne (hd : X.det = 1) (hu : ∀ i j, j < i → X i j = 0) (i : I n) : X i i ≠ 0 :=
  (Matrix.IsUpperTriangular.det_ne_zero_iff (M := X) (fun {_ _} h' => hu _ _ h')).mp
    (by rw [hd]; exact one_ne_zero) i

theorem upper (h : L.Relative M a) (hx : SplitIsometry X) (hy : SplitIsometry Y)
    (hd : X.det = 1) (hd' : Y.det = 1) (hb : IsBlockDiagonal (labels L) X)
    (hz : ∀ i j, Y (P a i) (P a j) = 0 ↔ X i j = 0) :
    (∀ i j, j < i → X i j = 0) ↔ ∀ i j, j < i → Y i j = 0 := by
  have lev (i j : I n) (he : X i j ≠ 0) : exponent .even L.level i = exponent .even L.level j :=
    neg_injective (show labels L i = labels L j from not_ne_iff.mp fun e => he (hb _ _ e))
  constructor
  · intro hu
    refine upper_of_off_rev (isotropic hy) ?_ ?_
    · intro j
      obtain ⟨j,rfl⟩ := (P a).surjective j
      exact mt (hz _ _).mp (diag_ne hd hu _)
    intro i j
    obtain ⟨i,rfl⟩ := (P a).surjective i
    obtain ⟨j,rfl⟩ := (P a).surjective j
    intro hij hn
    apply (hz _ _).mpr
    by_contra he
    have hlt := lt_of_le_of_ne (le_of_not_gt (fun e => he (hu _ _ e)))
      (fun e => hij.ne' (congrArg (P a) e))
    have hn' : i.rev ≠ j := fun e => hn ((Q_rev a i).symm.trans (congrArg (P a) e))
    exact (ordered h hlt hn' (lev _ _ he)).not_gt hij
  · intro hu
    refine upper_of_off_rev (isotropic hx) (fun i => mt (hz _ _).mpr (diag_ne hd' hu _)) ?_
    intro i j hij hn
    by_contra he
    have hlt := ordered h hij (fun e => hn (by rw [← e, Fin.rev_rev])) (lev _ _ he).symm
    exact he ((hz _ _).mp (hu _ _ hlt))

variable {G : Type*} [Group G] (read : G →* GeneralLinear (Kind.even.dim n) K)
  (ho : ∀ x, SplitIsometry (read x).val) {D E : Subgroup G}

/-- A split coordinate test for the connected Levi, including the determinant condition. -/
def Reads (L : Levi .even n) (D : Subgroup G) : Prop :=
  ∀ x, x ∈ D ↔ IsBlockDiagonal (labels L) (read x).val ∧ (read x).val.det = 1

include ho in
theorem based (hD : Reads read L D) (hE : Reads read M E) (h : L.Relative M a)
    {g : G} (hg : read g = mono K a) : Based (fun x => (read x).val) D E g := by
  have hz (x : G) (i j : I n) : (read (g*x*g⁻¹)).val (P a i) (P a j) = 0 ↔
      (read x).val i j = 0 := by
    apply monomial_zero (P a) (BC.Transporter.scalar K .even a) _ i j
    change (read _).val * (mono K a).val = (mono K a).val * (read _).val
    rw [← hg, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have det (x : G) : (read (g*x*g⁻¹)).val.det = (read x).val.det := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]
  constructor
  · intro x
    rw [hD, hE, det]
    exact and_congr_left fun hd => block h (ho x) (ho _) hd ((det x).trans hd) (hz x)
  · intro x hx
    obtain ⟨hb,hd⟩ := (hD x).mp hx
    exact ⟨upper h (ho x) (ho _) hd ((det x).trans hd) hb (hz x), diag_iff (hz x)⟩

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift
