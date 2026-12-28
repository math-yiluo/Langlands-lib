import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalLevi

/-! # Lie algebra entries in the classical matrix models -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup ClassicalTits ClassicalForm
open EvenOrthogonal.MatrixModel (mid mid' pairPerm_mid pairPerm_mid' pairPerm_of_ne)
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {K : Type*} [RCLike K] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {n : ℕ}

local instance linearTopology (n : ℕ) [h : IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)] :
    IsModuleTopology ℝ (Matrix (Coord .linear n) (Coord .linear n) K) := h

section Entries

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) G}

/-- A paired matrix unit has a nonzero entry if the companion lies elsewhere
or a coefficient can be chosen to avoid cancellation at the same position. -/
def Survives (F : FormLie R) (i j : Fin n) : Prop :=
  F.p j ≠ i ∨ ∃ a : K, a * F.c j ≠ F.σ a * F.c i

theorem Survives.hasEntry {F : FormLie R} (hs : F.Signs) {i j : Fin n}
    (h : Survives F i j) : HasEntry R i j := by
  by_cases hp : F.p j = i
  · obtain ⟨a, ha⟩ := h.resolve_left (not_not.mpr hp)
    refine ⟨_, F.paired_mem hs i j a, ?_⟩
    have hi : F.p i = j := by rw [← hp, F.invol]
    rw [FormLie.paired, Matrix.sub_apply, hp, hi, Matrix.single_apply_same,
      Matrix.single_apply_same, sub_ne_zero]
    exact ha
  refine ⟨_, F.paired_mem hs i j 1, ?_⟩
  rw [FormLie.paired, Matrix.sub_apply, Matrix.single_apply_same,
    Matrix.single_apply_of_row_ne hp, sub_zero, one_mul]
  exact (F.c j).ne_zero

theorem ClassicalEntries.linear {A : RealReductiveGroup (Matrix (Fin n) (Fin n) K)
    (GeneralLinear n K)} (hu : A.toUnits = MonoidHom.id _) : ClassicalEntries .linear n A where
  diff i j _ := by
    change HasEntry A i j
    refine ⟨Matrix.single i j 1, ?_, ?_⟩
    · rw [RealReductiveGroup.mem_lieAlgebra]
      intro t
      rw [hu]
      exact ⟨expUnit _ (t • Matrix.single i j (1 : K)), rfl⟩
    · rw [Matrix.single_apply_same]
      exact one_ne_zero
  sum h := (h rfl).elim
  short h := by cases h
  long h := by cases h

end Entries

/-- Complex conjugation supplies two scalar choices for a coincident pair. -/
theorem ClassicalEntries.unitary (n : ℕ) : ClassicalEntries .linear n (unitaryReal n) where
  diff i j _ := by
    apply Survives.hasEntry unitary_signs
    right
    by_contra! h
    have h₁ := h 1
    rw [map_one, one_mul, one_mul] at h₁
    have hI := h Complex.I
    rw [h₁] at hI
    have he := mul_right_cancel₀ ((unitaryLie n).c (left .linear i)).ne_zero hI
    change Complex.I = star Complex.I at he
    simp [eq_neg_iff_add_eq_zero, ← two_mul] at he
  sum h := (h rfl).elim
  short h := by cases h
  long h := by cases h

section Nonlinear

variable {κ : Kind} [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}

theorem ClassicalEntries.of_form (hk : κ ≠ .linear) (F : FormLie R) (hs : F.Signs)
    (hp : ∀ j, F.p j = j.rev ∨ F.p j = j)
    (hc : κ = .symplectic → ∀ i : Fin n, Survives F (left κ i) (left κ i).rev) :
    ClassicalEntries κ n R := by
  have hr (i j : Fin n) : (left κ j).rev ≠ left κ i := by
    intro h
    exact rev_left_not_lt κ hk j (by rw [h]; exact i.isLt)
  have hl (i j : Fin n) (hij : i < j) : left κ j ≠ left κ i := by
    intro h
    have he := congrArg Fin.val h.symm
    exact hij.ne (Fin.ext he)
  constructor
  · intro i j hij
    apply Survives.hasEntry hs
    left
    rcases hp (left κ j) with h | h
    · rw [h]
      exact hr i j
    · rw [h]
      exact hl i j hij
  · intro _ i j hij
    apply Survives.hasEntry hs
    left
    rcases hp (left κ j).rev with h | h
    · rw [h, Fin.rev_rev]
      exact hl i j hij
    · rw [h]
      exact hr i j
  · intro h
    subst κ
    let z : Coord .odd n := ⟨n, by simp only [Kind.dim]; omega⟩
    have hz : z.rev = z := Fin.ext (by simp only [Fin.val_rev, z, Kind.dim]; omega)
    refine ⟨z, le_rfl, by rw [hz], fun i => ?_⟩
    apply Survives.hasEntry hs
    left
    have he := (hp z).elim (fun h' => h'.trans hz) id
    rw [he]
    exact fun hi => i.isLt.ne (congrArg Fin.val hi.symm)
  · exact fun h i => Survives.hasEntry hs (hc h i)

end Nonlinear

open SplitBC (Mat gramSign)

local instance oddTopology (n : ℕ) [h : IsModuleTopology ℝ (Mat .oddSO n K)] :
    IsModuleTopology ℝ (Matrix (Coord .odd n) (Coord .odd n) K) := h

local instance symplecticTopology (n : ℕ) [h : IsModuleTopology ℝ (Mat .sp n K)] :
    IsModuleTopology ℝ (Matrix (Coord .symplectic n) (Coord .symplectic n) K) := h

local instance evenTopology (m : ℕ) [h : IsModuleTopology ℝ (evenMat m K)] :
    IsModuleTopology ℝ (Matrix (Coord .even (m + 1)) (Coord .even (m + 1)) K) := h

theorem ClassicalEntries.odd (n : ℕ) (K : Type*) [RCLike K]
    [IsModuleTopology ℝ (Mat .oddSO n K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat .oddSO n K)).IsPositive) :
    ClassicalEntries .odd n (bcGroup .oddSO n K hp) :=
  of_form (κ := .odd) (n := n) (by decide) (bcLie .oddSO n K hp) (bc_signs K .oddSO n hp)
    (fun _ => Or.inl rfl) (fun h => by cases h)

theorem ClassicalEntries.symplectic (n : ℕ) (K : Type*) [RCLike K]
    [IsModuleTopology ℝ (Mat .sp n K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat .sp n K)).IsPositive) :
    ClassicalEntries .symplectic n (bcGroup .sp n K hp) := by
  apply of_form (κ := .symplectic) (n := n) (by decide) (bcLie .sp n K hp)
    (bc_signs K .sp n hp) (fun _ => Or.inl rfl)
  intro _ i
  right
  refine ⟨1, ?_⟩
  rw [map_one, one_mul, one_mul]
  let j := left .symplectic i
  change (gramSign .sp n K j.rev.rev : K) ≠ (gramSign .sp n K j.rev : K)
  have hj : j.val < n := i.isLt
  have hr : n ≤ j.rev.val := le_of_not_gt (rev_left_not_lt .symplectic (by decide) i)
  rw [Fin.rev_rev, SplitBC.gramSign_of_lt (b := .sp) (x := j) hj,
    SplitBC.gramSign_of_le (b := .sp) (x := j.rev) hr, ite_eq_left rfl,
    Units.val_one, Units.val_neg, Units.val_one, ne_eq, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
  exact two_ne_zero

section Even

variable (m : ℕ) (s : Bool) (K : Type*) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

theorem evenPerm_cases (j : EvenOrthogonal.MatrixModel.Coord m) :
    evenPerm m s j = j.rev ∨ evenPerm m s j = j := by
  cases s
  · by_cases h : j = mid m
    · exact Or.inr (by rw [h]; exact pairPerm_mid m)
    by_cases h' : j = mid' m
    · exact Or.inr (by rw [h']; exact pairPerm_mid' m)
    exact Or.inl (pairPerm_of_ne h h')
  · exact Or.inl rfl

theorem ClassicalEntries.orthogonal :
    ClassicalEntries .even (m + 1) (evenModel m s K hp).full :=
  of_form (κ := .even) (n := m + 1) (by decide) (orthogonalLie m s K hp)
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (evenPerm_cases m s) (fun h => by cases h)

theorem ClassicalEntries.special :
    ClassicalEntries .even (m + 1) (specialGroup _ (evenModel m s K hp) rfl) :=
  of_form (κ := .even) (n := m + 1) (by decide) (specialLie m s K hp)
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (evenPerm_cases m s) (fun h => by cases h)

end Even

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
