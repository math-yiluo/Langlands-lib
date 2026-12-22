import Langlands.Endoscopy.GenericIntertwining.ArchimedeanResidualDet

/-! # Even orthogonal flags and the exceptional scope of MAN -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
open SmoothModel

variable (m : ℕ) (s : Bool) (K : Type*) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hr : s = false → ∀ a : K, star a = a)
  (lab : Coord m → ℤ) (hl : ∀ i, lab (evenPerm m s i) = -lab i)

/-- The exceptional full orthogonal flag has a split middle block of size two. -/
def ExceptionalFlag (s : Bool) (lab : Coord m → ℤ) : Prop := s = true ∧ IsResidualPlane lab

theorem ambient_specialFlag : (evenInclusion m s K hp).ambient (specialFlag m s K hp lab hl).pair =
    (orthogonalFlag m s K hp lab hl).pair := by
  rw [← Grading.ofPair_pair ((evenInclusion m s K hp).ambient _),
    ← Grading.ofPair_pair (orthogonalFlag m s K hp lab hl).pair]
  rfl

include hr

theorem orthogonal_levi (g : evenO m s K) :
    g ∈ (orthogonalFlag m s K hp lab hl).pair.leviSubgroup ↔
      IsBlockDiagonal lab g.val.val ∧ (ExceptionalFlag m s lab → g.val.val.det = 1) := by
  by_cases he : ExceptionalFlag m s lab
  · obtain ⟨hs, h⟩ := he
    subst s
    obtain ⟨D⟩ := ResidualPlane.nonempty_of_even (m := m) hl h
    simp only [show ExceptionalFlag m true lab from ⟨rfl,h⟩, true_implies]
    exact D.mem_levi_iff_det (orthogonalLie m true K hp) rfl rfl rfl _ splitIsometry_evenO g
  · have hn : s = true → ¬IsResidualPlane lab := fun h e => he ⟨h,e⟩
    simp only [he, false_implies, and_true]
    exact FlagPair.mem_levi_iff_of_scalar _ (orthogonal_scalar m s K hp hr lab hl hn) g

theorem orthogonal_induction (g : evenO m s K) :
    g ∈ (orthogonalFlag m s K hp lab hl).pair.inductionSubgroup ↔
      IsUpper lab g.val.val ∧ (ExceptionalFlag m s lab → g.val.val.det = 1) := by
  by_cases he : ExceptionalFlag m s lab
  · obtain ⟨hs, h⟩ := he
    subst s
    obtain ⟨D⟩ := ResidualPlane.nonempty_of_even (m := m) hl h
    simp only [show ExceptionalFlag m true lab from ⟨rfl,h⟩, true_implies]
    exact D.mem_induction_iff_det (orthogonalLie m true K hp) rfl rfl rfl _ splitIsometry_evenO g
  · have hn : s = true → ¬IsResidualPlane lab := fun h e => he ⟨h,e⟩
    simp only [he, false_implies, and_true]
    exact FlagPair.mem_induction_iff_of_scalar _ (orthogonal_scalar m s K hp hr lab hl hn) g

theorem special_levi (g : evenSO m s K) :
    g ∈ (specialFlag m s K hp lab hl).pair.leviSubgroup ↔ IsBlockDiagonal lab g.val.val := by
  rw [← (evenInclusion m s K hp).mem_levi, ambient_specialFlag,
    orthogonal_levi m s K hp hr lab hl]
  exact and_iff_left (fun _ => congrArg Units.val (MonoidHom.mem_ker.mp g.property.2))

theorem special_induction (g : evenSO m s K) :
    g ∈ (specialFlag m s K hp lab hl).pair.inductionSubgroup ↔ IsUpper lab g.val.val := by
  rw [← (evenInclusion m s K hp).mem_induction, ambient_specialFlag,
    orthogonal_induction m s K hp hr lab hl]
  exact and_iff_left (fun _ => congrArg Units.val (MonoidHom.mem_ker.mp g.property.2))

theorem special_induction_shape (hm : Monotone lab) (g : evenSO m s K) :
    g ∈ (specialFlag m s K hp lab hl).pair.inductionSubgroup ↔ g.val ∈ (shape lab).parabolic K := by
  rw [special_induction m s K hp hr lab hl, mem_parabolic_iff K hm]

theorem orthogonal_induction_shape (hm : Monotone lab) (g : evenO m s K) :
    g ∈ (orthogonalFlag m s K hp lab hl).pair.inductionSubgroup ↔
      g.val ∈ (shape lab).parabolic K ∧ (ExceptionalFlag m s lab → g.val.val.det = 1) := by
  rw [orthogonal_induction m s K hp hr lab hl, mem_parabolic_iff K hm]

omit hr

omit [IsModuleTopology ℝ (evenMat m K)] in
theorem reflection_block (he : lab (mid m) = lab (mid' m)) :
    IsBlockDiagonal lab (reflection m true K).val := by
  intro i j hij
  change (monomial (Equiv.swap (mid m) (mid' m)) (1 : Coord m → Kˣ)).val i j = 0
  rw [monomial_apply, ite_eq_right]
  intro e
  apply hij
  rw [e]
  by_cases h : j = mid m
  · rwa [h, Equiv.swap_apply_left, eq_comm]
  by_cases h' : j = mid' m
  · rwa [h', Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem residual_mid (h : IsResidualPlane lab) (hd : IsSelfDual lab) (hm : Monotone lab) :
    lab (mid m) = lab (mid' m) := by
  obtain ⟨D⟩ := ResidualPlane.nonempty_of_even (m := m) hd h
  have hmin : min D.a D.a.rev ≤ mid m := by
    rw [min_le_iff, Fin.le_def, Fin.le_def, val_mid, Fin.val_rev]
    simp only [SplitBC.size]
    omega
  have hmax : mid' m ≤ max D.a D.a.rev := by
    rw [le_max_iff, Fin.le_def, Fin.le_def, val_mid', Fin.val_rev]
    simp only [SplitBC.size]
    omega
  have h₁ := hm hmin
  have h₂ := hm hmax
  rw [hm.map_min, D.zero, D.zero_rev, min_self] at h₁
  rw [hm.map_max, D.zero, D.zero_rev, max_self] at h₂
  exact le_antisymm (hm (by rw [Fin.le_def, val_mid, val_mid']; omega)) (h₂.trans h₁)

theorem epsilon_exception (hd : IsSelfDual lab) (hm : Monotone lab) (h : IsResidualPlane lab) :
    (epsilon m true K).val ∈ (shape lab).parabolic K ∧
    epsilon m true K ∉ (orthogonalFlag m true K hp lab hd).pair.inductionSubgroup := by
  constructor
  · rw [mem_parabolic_iff K hm]
    exact fun i j hij => reflection_block m K lab (residual_mid m lab h hd hm) i j hij.ne'
  · rw [orthogonal_induction m true K hp (by simp) lab hd]
    intro he
    have he' : (reflection m true K).val.det = 1 := he.2 ⟨rfl,h⟩
    rw [reflection_det] at he'
    norm_num at he'

include hr in
theorem orthogonal_induction_all_iff (hm : Monotone lab) :
    (∀ g : evenO m s K, g ∈ (orthogonalFlag m s K hp lab hl).pair.inductionSubgroup ↔
      g.val ∈ (shape lab).parabolic K) ↔ ¬ExceptionalFlag m s lab := by
  constructor
  · rintro hall ⟨hs,h⟩
    subst s
    obtain ⟨he,hn⟩ := epsilon_exception m K hp lab hl hm h
    exact hn ((hall _).mpr he)
  · intro hn g
    rw [orthogonal_induction_shape m s K hp hr lab hl hm]
    simp only [hn, false_implies, and_true]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
