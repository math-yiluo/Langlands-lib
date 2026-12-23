import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenFlags
import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # Geometric flag descriptions of archimedean induction subgroups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks
open scoped _root_.Matrix

section Linear

variable {N : ℕ} {K : Type*} [Field K] (lab : Fin N → ℤ)

/-- The coordinate subspace spanned by the axes of label at most `t`. -/
def step (K : Type*) [Field K] (t : ℤ) : Submodule K (Fin N → K) where
  carrier := {v | ∀ i, t < lab i → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro v w hv hw i hi
    rw [Pi.add_apply, hv i hi, hw i hi, add_zero]
  smul_mem' := by
    intro r v hv i hi
    rw [Pi.smul_apply, hv i hi, smul_zero]

/-- Stabilizing the whole filtration, with no ordering hypothesis on the axes. -/
def FixesFlag (g : GeneralLinear N K) : Prop :=
  ∀ t, (step lab K t).map (Matrix.toLin' g.val) = step lab K t

private theorem maps_steps_iff (X : Matrix (Fin N) (Fin N) K) (d : ℤ) :
    (∀ t, ∀ v ∈ step lab K t, X *ᵥ v ∈ step lab K (t+d)) ↔
      ∀ i j, lab j + d < lab i → X i j = 0 := by
  constructor
  · intro h i j hij
    have hv : Pi.single j (1 : K) ∈ step lab K (lab j) := by
      intro k hk
      exact Pi.single_eq_of_ne (show k ≠ j from fun e => (lt_irrefl _ (e ▸ hk))) _
    have he := h (lab j) _ hv i hij
    rw [Matrix.mulVec_single_one] at he
    exact he
  · intro h t v hv i hi
    change (∑ j, X i j * v j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : t < lab j
    · rw [hv j hj, mul_zero]
    · rw [h i j (by omega), zero_mul]

theorem upper_iff_fixes (g : GeneralLinear N K) : IsUpper lab g.val ↔ FixesFlag lab g := by
  have hm := maps_steps_iff lab g.val 0
  simp only [add_zero] at hm
  rw [← show (∀ t, ∀ v ∈ step lab K t, g.val *ᵥ v ∈ step lab K t) ↔ IsUpper lab g.val from hm]
  constructor
  · intro h t
    have hi : Function.Injective (Matrix.toLin' g.val) :=
      Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      exact h t v hv
    · exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm
  · intro h t v hv
    exact (h t).le (Submodule.mem_map_of_mem hv)

theorem diagonal_iff_fixes (g : GeneralLinear N K) :
    IsBlockDiagonal lab g.val ↔ FixesFlag lab g ∧ FixesFlag (-lab) g := by
  rw [← upper_iff_fixes, ← upper_iff_fixes]
  constructor
  · intro h
    exact ⟨fun i j hij => h i j (ne_of_gt hij),
      fun i j hij => h i j (ne_of_lt (neg_lt_neg_iff.mp hij))⟩
  · rintro ⟨h,h'⟩ i j hij
    rcases lt_or_gt_of_ne hij with he | he
    · exact h' i j (neg_lt_neg he)
    · exact h i j he

theorem unipotent_iff_lowers (g : GeneralLinear N K) :
    IsUpper lab g.val ∧ IsUnitDiagonal lab g.val ↔
      ∀ t, ∀ v ∈ step lab K t, g.val *ᵥ v - v ∈ step lab K (t-1) := by
  have h := maps_steps_iff lab (g.val - 1) (-1)
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← sub_eq_add_neg, Matrix.sub_apply,
    sub_eq_zero] at h
  rw [h]
  constructor
  · rintro ⟨hu,hd⟩ i j hij
    rcases lt_or_eq_of_le (show lab j ≤ lab i by omega) with he | he
    · rw [hu i j he, Matrix.one_apply_ne (show i ≠ j from fun e => he.ne (congrArg lab e.symm))]
    · exact hd i j he.symm
  · intro hx
    refine ⟨?_, fun i j hij => hx i j (by omega)⟩
    intro i j hij
    rw [hx i j (by omega), Matrix.one_apply_ne (show i ≠ j from fun e => hij.ne (congrArg lab e.symm))]

end Linear

namespace FlagPair

variable {N : ℕ} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}
  {lab : Fin N → ℤ} (P : FlagPair R lab)

theorem mem_induction_iff_fixes (hs : P.HasScalarSplit) (g : G) :
    g ∈ P.pair.inductionSubgroup ↔ FixesFlag lab (R.toUnits g) :=
  (P.mem_induction_iff_of_scalar hs g).trans (upper_iff_fixes lab _)

theorem mem_levi_iff_fixes (hs : P.HasScalarSplit) (g : G) :
    g ∈ P.pair.leviSubgroup ↔ FixesFlag lab (R.toUnits g) ∧ FixesFlag (-lab) (R.toUnits g) :=
  (P.mem_levi_iff_of_scalar hs g).trans (diagonal_iff_fixes lab _)

theorem mem_nilradical_iff_lowers (g : G) : g ∈ P.pair.nilradicalSubgroup ↔
    ∀ t, ∀ v ∈ step lab K t, (R.toUnits g).val *ᵥ v - v ∈ step lab K (t-1) :=
  (P.mem_nilradicalSubgroup_iff g).trans (unipotent_iff_lowers lab _)

end FlagPair

section Even

open EvenOrthogonal.MatrixModel
variable (m : ℕ) (s : Bool) (K : Type*) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hr : s = false → ∀ a : K, star a = a)
  (lab : Coord m → ℤ) (hl : ∀ i, lab (evenPerm m s i) = -lab i)

include hr

theorem special_fixes (g : evenSO m s K) :
    g ∈ (specialFlag m s K hp lab hl).pair.inductionSubgroup ↔ FixesFlag lab g.val :=
  (special_induction m s K hp hr lab hl g).trans (upper_iff_fixes lab _)

theorem special_fixes_both (g : evenSO m s K) :
    g ∈ (specialFlag m s K hp lab hl).pair.leviSubgroup ↔
      FixesFlag lab g.val ∧ FixesFlag (-lab) g.val :=
  (special_levi m s K hp hr lab hl g).trans (diagonal_iff_fixes lab _)

theorem orthogonal_fixes (g : evenO m s K) :
    g ∈ (orthogonalFlag m s K hp lab hl).pair.inductionSubgroup ↔
      FixesFlag lab g.val ∧ (ExceptionalFlag m s lab → g.val.val.det = 1) :=
  (orthogonal_induction m s K hp hr lab hl g).trans (and_congr_left' (upper_iff_fixes lab _))

theorem orthogonal_fixes_both (g : evenO m s K) :
    g ∈ (orthogonalFlag m s K hp lab hl).pair.leviSubgroup ↔
      (FixesFlag lab g.val ∧ FixesFlag (-lab) g.val) ∧ (ExceptionalFlag m s lab → g.val.val.det = 1) :=
  (orthogonal_levi m s K hp hr lab hl g).trans (and_congr_left' (diagonal_iff_fixes lab _))

omit hr [IsModuleTopology ℝ (evenMat m K)] in
private theorem residual_swap (D : ResidualPlane lab) :
    ∃ g : evenO m true K, (FixesFlag lab g.val ∧ FixesFlag (-lab) g.val) ∧ g.val.val.det = -1 := by
  let p := Equiv.swap D.a D.a.rev
  have he (j : Coord m) : p j.rev = (p j).rev := by
    have h := Fin.rev_injective.swap_apply D.a D.a.rev j
    rw [Fin.rev_rev, Equiv.swap_comm] at h
    exact h
  let g := monomial p (1 : Coord m → Kˣ)
  have hg : g ∈ evenO m true K :=
    monomial_transpose_mul_monomial p Fin.revPerm (1 : Coord m → Kˣ) 1 he (fun _ => by simp)
  refine ⟨⟨g, hg⟩, (diagonal_iff_fixes lab g).mp ?_, ?_⟩
  · intro i j hij
    rw [show g = monomial p (1 : Coord m → Kˣ) from rfl, monomial_apply, ite_eq_right]
    intro e
    exact (hij ((congrArg lab e).trans
      (Equiv.apply_swap_eq_self (D.zero.trans D.zero_rev.symm) j))).elim
  · change (monomial p (1 : Coord m → Kˣ)).val.det = -1
    rw [det_monomial, Equiv.Perm.sign_swap D.ne]
    simp

/-- This criterion applies even when the residual axes are not consecutive. -/
theorem orthogonal_fixes_all_iff :
    (∀ g : evenO m s K, g ∈ (orthogonalFlag m s K hp lab hl).pair.inductionSubgroup ↔
      FixesFlag lab g.val) ↔ ¬ExceptionalFlag m s lab := by
  constructor
  · rintro hall ⟨hs, h⟩
    subst s
    obtain ⟨D⟩ := ResidualPlane.nonempty_of_even hl h
    obtain ⟨g, hg, hd⟩ := residual_swap m K lab D
    have he := ((orthogonal_fixes m true K hp hr lab hl g).mp ((hall g).mpr hg.1)).2 ⟨rfl, h⟩
    rw [hd] at he
    norm_num at he
  · intro hn g
    exact (orthogonal_fixes m s K hp hr lab hl g).trans
      (and_iff_left fun he => (hn he).elim)

end Even

section Standard

open SplitBC
variable {n : ℕ} (b : Family) (K : Type*) [RCLike K] [IsModuleTopology ℝ (Mat b n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b n K)).IsPositive)
  (c : EvenOrthogonal.Cuts n)

theorem bc_fixes (g : points b n K) :
    g ∈ (bcStandard b n K hp c).pair.inductionSubgroup ↔
      ∀ k ∈ c.ends, (flag b n K k).map (Matrix.toLin' g.val.val) = flag b n K k :=
  ((bcStandard b n K hp c).mem_induction_iff_shape
    (bc_scalar K b n hp _ (cutLabel_isSelfDual c)) (cutLabel_monotone c) g).trans
      (LeviBlocks.flagStabilizer_iff c g)

theorem unitary_fixes (g : QuasiSplitUnitary.groupOf Complex.conjAe (size b n)) :
    g ∈ (unitaryStandard b c).pair.inductionSubgroup ↔
      ∀ k ∈ c.ends, (flag b n ℂ k).map (Matrix.toLin' g.val.val) = flag b n ℂ k :=
  ((unitaryStandard b c).mem_induction_iff_shape
    (unitary_scalar _ (cutLabel_isSelfDual c)) (cutLabel_monotone c) g).trans
      (QuasiSplitUnitary.flagStabilizer_iff Complex.conjAe (by ext z; simp) c g)

end Standard
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
