import Langlands.Endoscopy.GenericIntertwining.ArchimedeanResidualPlane

/-! # Determinant and the two axes of a split orthogonal plane -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
open scoped _root_.Matrix

variable {n : ℕ} {lab : Fin n → ℤ} {K : Type*} [RCLike K]
local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- The column pairing for the split symmetric antidiagonal form. -/
def SplitIsometry (X : Mat) : Prop :=
  ∀ i j, ∑ k, X k.rev i * X k j = if i = j.rev then 1 else 0

namespace ResidualPlane

variable (D : ResidualPlane lab) {X : Matrix (Fin n) (Fin n) K}

private theorem det_of_axis (ho : SplitIsometry X) (hb : IsBlockDiagonal lab X)
    (ha : X D.a.rev D.a = 0) : X.det = 1 := by
  let p (i : Fin n) := 0 < lab i ∨ i = D.a
  have hr (i : Fin n) : p i.rev ↔ ¬p i := by
    by_cases h : lab i = 0
    · rcases D.only i h with rfl | rfl <;> simp [p, D.zero, D.zero_rev, D.ne.symm]
    · have hi : i ≠ D.a := fun e => h ((congrArg lab e).trans D.zero)
      have hj : i.rev ≠ D.a := by
        intro e
        apply h
        rw [← Fin.rev_rev i, e, D.zero_rev]
      unfold p
      rw [D.dual i, or_iff_left hj, or_iff_left hi]
      omega
  have hz (i) (hi : ¬p i) (j) (hj : p j) : X i j = 0 := by
    by_cases he : lab i = lab j
    · rcases hj with hp | rfl
      · exact (hi (.inl (he.symm ▸ hp))).elim
      · rcases D.only i (he.trans D.zero) with rfl | rfl
        · exact (hi (.inr rfl)).elim
        · exact ha
    · exact hb i j he
  let e : Subtype p ≃ {i // ¬p i} :=
    { toFun i := ⟨i.val.rev, fun h => (hr i.val).mp h i.property⟩
      invFun i := ⟨i.val.rev, (hr i.val).mpr i.property⟩
      left_inv i := Subtype.ext (Fin.rev_rev _)
      right_inv i := Subtype.ext (Fin.rev_rev _) }
  let A := X.toSquareBlockProp p
  let B := (X.toSquareBlockProp fun i => ¬p i).submatrix e e
  have hprod : B.transpose * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : Subtype p, X k.val.rev i.val.rev * X k.val j.val) = _
    let f (k : Fin n) := X k.rev i.val.rev * X k j.val
    calc
      _ = ∑ k ∈ Finset.univ.filter p, f k :=
        (Finset.sum_subtype (p := p) _ (by simp) f).symm
      _ = ∑ k, f k := Finset.sum_subset (Finset.filter_subset _ _) (by
        intro k hk hn
        rw [Finset.mem_filter] at hn
        simp [f, hz k (fun h => hn ⟨hk,h⟩) j j.property])
      _ = _ := by
        unfold f
        rw [ho i.val.rev j.val]
        simp [Subtype.val_inj]
  have hd := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at hd
  unfold B A at hd
  rw [Matrix.det_submatrix_equiv_self] at hd
  rw [Matrix.twoBlockTriangular_det X p hz, mul_comm, hd]

private theorem axis_of_det (ho : SplitIsometry X) (hb : IsBlockDiagonal lab X)
    (hd : X.det = 1) : X D.a.rev D.a = 0 := by
  by_contra hn
  have haa : X D.a D.a = 0 := by
    have h := ho D.a D.a
    rw [ite_eq_right D.ne, ← Finset.sum_subset (Finset.subset_univ {D.a,D.a.rev})] at h
    · rw [Finset.sum_pair D.ne, Fin.rev_rev, mul_comm (X D.a D.a), ← two_mul] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_left hn
    · intro k _ hk
      rw [hb k D.a (fun e => hk (by simpa using D.only k (e.trans D.zero))), mul_zero]
  let s := Equiv.swap D.a D.a.rev
  have hs (i : Fin n) : s i.rev = (s i).rev := by
    by_cases h : i = D.a
    · simp [s, h]
    by_cases h' : i = D.a.rev
    · simp [s, h']
    have h₁ : i.rev ≠ D.a := fun e => h' (by rw [← e, Fin.rev_rev])
    have h₂ : i.rev ≠ D.a.rev := fun e => h (Fin.rev_injective e)
    unfold s
    rw [Equiv.swap_apply_of_ne_of_ne h h', Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hl (i : Fin n) : lab (s i) = lab i := by
    by_cases h : i = D.a
    · simp [s, h, D.zero, D.zero_rev]
    by_cases h' : i = D.a.rev
    · simp [s, h', D.zero, D.zero_rev]
    rw [show s i = i from Equiv.swap_apply_of_ne_of_ne h h']
  have ho' : SplitIsometry (X.submatrix s id) := by
    intro i j
    rw [← ho i j]
    exact Fintype.sum_equiv s _ _ fun k => by simp only [Matrix.submatrix_apply, id, hs]
  have hb' : IsBlockDiagonal lab (X.submatrix s id) :=
    fun i j h => hb (s i) j (by rwa [hl])
  have hd' := D.det_of_axis ho' hb' (by simp [s, haa])
  rw [Matrix.det_permute, hd] at hd'
  unfold s at hd'
  rw [Equiv.Perm.sign_swap D.ne] at hd'
  norm_num at hd'

theorem preservesAxes_iff_det (ho : SplitIsometry X) (hb : IsBlockDiagonal lab X) :
    D.PreservesAxes X ↔ X.det = 1 := by
  refine ⟨fun h => D.det_of_axis ho hb h.2, fun h => ⟨?_, D.axis_of_det ho hb h⟩⟩
  let E : ResidualPlane lab := ⟨D.dual, D.a.rev, by rw [Fin.rev_rev]; exact D.ne.symm,
    D.zero_rev, fun k hk => by rw [Fin.rev_rev]; exact (D.only k hk).symm⟩
  have he := E.axis_of_det ho hb h
  change X D.a.rev.rev D.a.rev = 0 at he
  rwa [Fin.rev_rev] at he

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) G}
  (F : FormLie R) (hp : F.p = Fin.revPerm) (hc : F.c = 1) (hσ : F.σ = AlgEquiv.refl)
  (P : FlagPair R lab) (ho : ∀ g, SplitIsometry (R.toUnits g).val)

include D hp hc hσ ho

theorem mem_levi_iff_det (g : G) : g ∈ P.pair.leviSubgroup ↔
    IsBlockDiagonal lab (R.toUnits g).val ∧ (R.toUnits g).val.det = 1 := by
  rw [D.mem_levi_iff F hp hc hσ P]
  exact and_congr_right (D.preservesAxes_iff_det (ho g))

theorem mem_induction_iff_det (g : G) : g ∈ P.pair.inductionSubgroup ↔
    IsUpper lab (R.toUnits g).val ∧ (R.toUnits g).val.det = 1 := by
  rw [P.mem_induction_iff]
  apply and_congr_right
  intro hu
  constructor
  · rintro ⟨z,hz,e⟩
    rw [← P.blocks_det hu, ← e]
    exact ((D.mem_levi_iff_det F hp hc hσ P ho z).mp hz).2
  · intro hd
    obtain ⟨z,hz⟩ := P.exists_blocks hu
    refine ⟨z,(D.mem_levi_iff_det F hp hc hσ P ho z).mpr ?_,hz⟩
    rw [hz, P.blocks_det hu]
    exact ⟨FlagPair.blocks_diagonal _,hd⟩

end ResidualPlane

theorem splitIsometry_of_form {X : Mat}
    (h : Xᵀ * (monomial Fin.revPerm (1 : Fin n → Kˣ)).val * X =
      (monomial Fin.revPerm (1 : Fin n → Kˣ)).val) : SplitIsometry X := by
  intro i j
  have e := Matrix.ext_iff.mpr h i j
  rw [transpose_mul_monomial_mul_apply, monomial_apply] at e
  simpa only [Pi.one_apply, Units.val_one, Fin.revPerm_apply, mul_one] using e

theorem splitIsometry_evenO {m : ℕ} (g : evenO m true K) : SplitIsometry g.val.val :=
  splitIsometry_of_form g.property

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
