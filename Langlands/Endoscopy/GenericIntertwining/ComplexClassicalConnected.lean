import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedParameter
import Langlands.Representation.RealReductive.PositiveCartanChamber
import Langlands.Representation.RealReductive.IdentityComponentCompactCartanFormula
import Langlands.Representation.RealReductive.CompactCartanSplitCenter

noncomputable section

open Set Langlands.RealReductive Langlands.LinearLieGroup

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm
open scoped _root_.Matrix
open RealReductiveGroup
open private trace_max_conditions adjoint_mem_pSpace from
  Langlands.Representation.RealReductive.PositiveCartanChamber

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem compact_order (X D : R.lieAlgebra) (hX : X ∈ R.pSpace) (hD : D ∈ R.pSpace) :
    ∃ k : R.maximalCompact, let T := R.adjoint (k : G) X
      ⁅T, D⁆ = 0 ∧ ∀ (Y : R.lieAlgebra) (a b : ℝ), Y ≠ 0 →
        ⁅T, Y⁆ = a • Y → ⁅D, Y⁆ = b • Y → 0 < b → 0 ≤ a := by
  let F (k : R.maximalCompact) :=
    involutionTraceForm R.dagger (R.adjoint (k : G) X : R.lieAlgebra) D
  have hc : Continuous F := by
    have hU : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hco : Continuous (fun k : R.maximalCompact =>
        ((R.adjoint (k : G) X : R.lieAlgebra) : A)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hU).mul continuous_const).mul
        (Units.continuous_val.comp hU.inv)
    exact (((involutionTraceForm R.dagger).flip (D : A)).continuous_of_finiteDimensional).comp hco
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set R.maximalCompact).Nonempty)
    hc.continuousOn
  let T := R.adjoint (k₀ : G) X
  have hT : T ∈ R.pSpace := adjoint_mem_pSpace R k₀ hX
  have hmax (j : R.maximalCompact) :
      involutionTraceForm R.dagger (R.adjoint (j : G) T : R.lieAlgebra) D ≤
        involutionTraceForm R.dagger (T : A) D := by
    have hm : F (j * k₀) ≤ F k₀ := hk₀ (show j * k₀ ∈ univ from trivial)
    simpa only [F, T, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hm
  exact ⟨k₀, trace_max_conditions R T D hT hD hmax⟩

private theorem connected_order (X D : R.lieAlgebra) (hX : X ∈ R.pSpace) (hD : D ∈ R.pSpace) :
    ∃ k ∈ Subgroup.connectedComponentOfOne G, let T := R.adjoint k X
      ⁅T, D⁆ = 0 ∧ ∀ (Y : R.lieAlgebra) (a b : ℝ), Y ≠ 0 →
        ⁅T, Y⁆ = a • Y → ⁅D, Y⁆ = b • Y → 0 < b → 0 ≤ a := by
  let e := R.identityComponentLieAlgebraEquiv
  obtain ⟨k, hc, hr⟩ := compact_order R.identityComponent (e.symm X) (e.symm D)
    (R.identityComponent.mem_pSpace.mpr (R.mem_pSpace.mp hX))
    (R.identityComponent.mem_pSpace.mpr (R.mem_pSpace.mp hD))
  refine ⟨k.val.val, k.val.property, Subtype.ext (congrArg (fun Z : R.identityComponent.lieAlgebra => (Z : A)) hc), ?_⟩
  intro Y a b hY ha hb
  exact hr (e.symm Y) a b (by simpa using hY) (Subtype.ext (congrArg (fun Z : R.lieAlgebra => (Z : A)) ha))
    (Subtype.ext (congrArg (fun Z : R.lieAlgebra => (Z : A)) hb))

end

section
variable {N : ℕ}

theorem exists_perm_nonzero (g : GeneralLinear N ℂ) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, (g : Matrix (Fin N) (Fin N) ℂ) (σ i) i ≠ 0 := by
  have h : (g : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero
  rw [Matrix.det_apply'] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ i)⟩

private def level (i : Fin N) : ℝ := borelLabel N i

private theorem level_rev (i : Fin N) : level i.rev = -level i := by
  simp [level, borelLabel_rev]

private theorem level_strict : StrictMono (@level N) := by
  intro i j hij
  unfold level
  exact_mod_cast (show borelLabel N i < borelLabel N j by unfold borelLabel; omega)

private theorem adj_mono {α : Type*} [Preorder α] (f : Fin N → α)
    (h : ∀ i j, j.val + 1 = i.val → f j ≤ f i) : Monotone f := by
  cases N with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact Fin.monotone_iff_le_succ.mpr fun i => h i.succ i.castSucc rfl

private theorem diag_comm {T : Matrix (Fin N) (Fin N) ℂ}
    (h : Commute T (Matrix.diagonal fun i => (level i : ℂ))) :
    T = Matrix.diagonal (fun i => T i i) := by
  ext i j
  by_cases hij : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ hij]
  by_contra hne
  exact hij (level_strict.injective (Complex.ofReal_injective
    ((diagonal_commute_iff _ _).mp h.symm i j hne)))

private theorem diag_bracket (d : Fin N → ℝ) (hd : ∀ i, d i.rev = -d i)
    (i j : Fin N) (z w : ℂ) :
    ⁅Matrix.diagonal (fun k => (d k : ℂ)), Matrix.single i j z - Matrix.single j.rev i.rev w⁆ =
      (d i - d j) • (Matrix.single i j z - Matrix.single j.rev i.rev w) := by
  rw [lie_sub, smul_sub]
  have aux (r s : Fin N) (x : ℂ) :
      ⁅Matrix.diagonal (fun k => (d k : ℂ)), Matrix.single r s x⁆ =
        (d r - d s) • Matrix.single r s x := by
    ext a b
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub]
    by_cases h : r = a ∧ s = b
    · rcases h with ⟨rfl, rfl⟩; ring
    · simp [h]
  rw [aux, aux, hd, hd, neg_sub_neg]

end

open private alternating_coeff from Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalLevi

section
variable (b : Family) (n : ℕ)

private abbrev form := bcLie b n ℂ (isPositive_ofStar_complexMatrix _)

private def regularD : (bcComplex b n).lieAlgebra :=
  ⟨Matrix.diagonal (fun i => (level i : ℂ)), ((form b n).grading level level_rev).lie⟩

private theorem regularD_mem : regularD b n ∈ (bcComplex b n).pSpace :=
  (bcComplex b n).mem_pSpace.mpr ((form b n).grading level level_rev).fixed

private theorem paired_ne (i j : Index b n) (h : j.val + 1 = i.val) :
    (form b n).paired i j 1 ≠ 0 := by
  intro he
  have hij := congrArg (fun M : Mat b n ℂ => M i j) he
  change (Matrix.single i j (1 * (gramSign b n ℂ j.rev : ℂ)) -
    Matrix.single j.rev i.rev (1 * (gramSign b n ℂ i.rev : ℂ))) i j = 0 at hij
  by_cases hr : j.rev = i
  · subst i
    cases b with
    | oddSO =>
      have hh : j.rev.val = 2 * n + 1 - (j.val + 1) := Fin.val_rev j
      omega
    | sp =>
      simp only [Matrix.sub_apply, Fin.rev_rev, Matrix.single_apply_same, one_mul,
        alternating_coeff] at hij
      exact (gramSign .sp n ℂ j).ne_zero (by linear_combination -hij / 2)
  · simp [hr] at hij

private theorem lie_rev (X : (bcComplex b n).lieAlgebra) (i : Index b n) :
    (X : Mat b n ℂ) i.rev i.rev = -(X : Mat b n ℂ) i i := by
  have h := ((form b n).mem X).mp X.property i i
  change (X : Mat b n ℂ) i.rev i.rev * _ + _ * (X : Mat b n ℂ) i i = 0 at h
  rw [mul_comm, ← mul_add] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (Units.ne_zero _))

private theorem ordered_eq (T : (bcComplex b n).lieAlgebra)
    (horder : ∀ (Y : (bcComplex b n).lieAlgebra) (a c : ℝ), Y ≠ 0 →
      ⁅T, Y⁆ = a • Y → ⁅regularD b n, Y⁆ = c • Y → 0 < c → 0 ≤ a)
    (σ : Equiv.Perm (Index b n))
    (hT : (T : Mat b n ℂ) = Matrix.diagonal (fun i => (level (σ i) : ℂ))) :
    T = regularD b n := by
  have hrev (i : Index b n) : level (σ i.rev) = -level (σ i) := by
    have hr := lie_rev b n T i
    rw [hT, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hr
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, hr]
  have hmono : Monotone σ := by
    apply adj_mono
    intro i j h
    let Y : (bcComplex b n).lieAlgebra :=
      ⟨_, (form b n).paired_mem (bc_signs ℂ b n _) i j 1⟩
    have hne : Y ≠ 0 := fun h0 => paired_ne b n i j h (congrArg Subtype.val h0)
    apply level_strict.le_iff_le.mp
    apply sub_nonneg.mp
    refine horder Y _ (level i - level j) hne ?_ ?_ (sub_pos.mpr (level_strict (by omega)))
    · apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, hT]
      exact diag_bracket (fun i => level (σ i)) hrev i j (1 * ((form b n).c j : ℂ))
        (1 * ((form b n).c i : ℂ))
    · apply Subtype.ext
      exact diag_bracket level level_rev i j (1 * ((form b n).c j : ℂ))
        (1 * ((form b n).c i : ℂ))
  have hid : ∀ i, σ i = i := fun i =>
    DFunLike.congr_fun (OrderHom.eq_id_of_injective ⟨σ, hmono⟩ σ.injective) i
  apply Subtype.ext
  rw [hT]
  simp only [hid]
  rfl

theorem diag_intertwine {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (d e : Fin N → ℂ) (he : A * Matrix.diagonal d = Matrix.diagonal e * A)
    {i j : Fin N} (h : A i j ≠ 0) : d j = e i := by
  have hij := congrArg (fun B => B i j) he
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  exact mul_left_cancel₀ h (hij.trans (mul_comm _ _))

private theorem ordered_conjugate (g : points b n ℂ)
    (hc : ⁅(bcComplex b n).adjoint g (regularD b n), regularD b n⁆ = 0)
    (hr : ∀ (Y : (bcComplex b n).lieAlgebra) (a c : ℝ), Y ≠ 0 →
      ⁅(bcComplex b n).adjoint g (regularD b n), Y⁆ = a • Y →
      ⁅regularD b n, Y⁆ = c • Y → 0 < c → 0 ≤ a) : g ∈ torus b n ℂ := by
  let T := (bcComplex b n).adjoint g (regularD b n)
  let D := Matrix.diagonal (fun i : Index b n => (level i : ℂ))
  have hcomm : Commute (T : Mat b n ℂ) D := sub_eq_zero.mp (show
      (T : Mat b n ℂ) * D - D * T = 0 from congrArg Subtype.val hc)
  let M := g.val.val
  have hmul : M * D = (T : Mat b n ℂ) * M := by
    change M * D = (M * D * (g.val⁻¹).val) * g.val.val
    rw [mul_assoc (M * D), g.val.inv_mul, mul_one]
  obtain ⟨σ, hσ⟩ := exists_perm_nonzero g.val
  have heq : T = regularD b n := by
    refine ordered_eq b n T hr σ.symm ?_
    have ht := diag_comm hcomm
    rw [ht] at hmul ⊢
    congr 1
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [Equiv.symm_apply_apply]
    exact (diag_intertwine M (fun i => (level i : ℂ)) _ hmul (hσ j)).symm
  rw [heq] at hmul
  have hm : M = Matrix.diagonal (fun i => M i i) := diag_comm hmul
  refine ((torusStatement ℂ b n).2.2 g).mpr fun i j hij => ?_
  change M i j = 0
  rw [hm, Matrix.diagonal_apply_ne _ hij]

/-- The standard diagonal homomorphism with codomain the classical group. -/
def bcDiag : (Fin n → ℂˣ) →* points b n ℂ :=
  (diagonal b).codRestrict (points b n ℂ) (torusStatement ℂ b n).2.1

theorem continuous_bcDiag : Continuous (bcDiag b n) := by
  have h₁ : Continuous fun t : Fin n → ℂˣ => (diagonal b t).val := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    change Continuous fun t : Fin n → ℂˣ => (weight b i t).val
    apply Units.continuous_val.comp
    change Continuous fun t : Fin n → ℂˣ => weight b i t
    rcases coord_cases b i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨hi, hi'⟩
    · simpa only [weight_row_eq] using (continuous_apply j : Continuous fun t : Fin n → ℂˣ => t j)
    · simp only [weight_rev_row]; exact (continuous_apply j).inv
    · simp only [weight_middle b _ hi hi']; exact continuous_const
  apply Continuous.subtype_mk
  refine Units.continuous_iff.mpr ⟨h₁, ?_⟩
  simpa only [Function.comp_def, map_inv] using h₁.comp continuous_inv

private theorem torus_connected : torus b n ℂ ≤ Subgroup.connectedComponentOfOne (points b n ℂ) := by
  rintro g ⟨t, ht⟩
  have hg : bcDiag b n t = g := Subtype.ext ht
  have h := (continuous_bcDiag b n).mapsTo_connectedComponent 1
    (show t ∈ connectedComponent (1 : Fin n → ℂˣ) by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [map_one, hg] at h
  exact h

/-- The complex classical group is connected, including the rank zero case. -/
theorem bc_connectedSpace : ConnectedSpace (points b n ℂ) := by
  let R := bcComplex b n
  refine connectedSpace_iff_connectedComponent.mpr ⟨1, eq_univ_of_forall fun g => ?_⟩
  obtain ⟨e, he⟩ := (cartanDecomposition _ _ R).1
  obtain ⟨⟨k, X⟩, hg⟩ := e.surjective g
  rw [show e (k, X) = (k : points b n ℂ) * R.exp X from congrFun he (k, X)] at hg
  rw [← hg]
  let C := Subgroup.connectedComponentOfOne (points b n ℂ)
  refine C.mul_mem ?_ (R.exp_mem_connectedComponentOfOne _)
  let D := regularD b n
  have hD := regularD_mem b n
  obtain ⟨j, hj, hcomm, horder⟩ := connected_order R (R.adjoint k D) D
    (adjoint_mem_pSpace R k hD) hD
  have hm : j * k.val ∈ C := by
    apply torus_connected b n
    apply ordered_conjugate
    · rw [map_mul, LinearEquiv.mul_apply]; exact hcomm
    · rw [map_mul, LinearEquiv.mul_apply]; exact horder
  simpa only [inv_mul_cancel_left] using C.mul_mem (C.inv_mem hj) hm

private theorem adj_const {N : ℕ} (f : Fin N → ℂ)
    (h : ∀ i j, j.val + 1 = i.val → f j = f i) (i j : Fin N) : f i = f j := by
  suffices ∀ r s : Fin N, r ≤ s → f r = f s by
    rcases le_total i j with hij | hji
    · exact this i j hij
    · exact (this j i hji).symm
  have hm := adj_mono (fun i => ({f i} : Set ℂ)) (fun a b hab => by rw [h a b hab])
  exact fun r s hrs => hm hrs (show f r ∈ ({f r} : Set ℂ) from rfl)

theorem bc_lieSplitComponent : (bcComplex b n).lieSplitComponent = ⊥ := by
  refine eq_bot_iff.mpr fun X hX => ?_
  have hc := (bcComplex b n).commute_of_mem_lieSplitComponent hX
  have hd := diag_comm (hc (regularD b n))
  let d (i : Index b n) := (X : Mat b n ℂ) i i
  have hadj (i j : Index b n) (h : j.val + 1 = i.val) : d j = d i := by
    let Y := (form b n).paired i j 1
    have hey := hc ⟨Y, (form b n).paired_mem (bc_signs ℂ b n _) i j 1⟩
    rw [hd] at hey
    by_contra hne
    apply paired_ne b n i j h
    ext a c
    have ht : d a ≠ d c → Y a c = 0 := fun hh => by
      by_contra hn
      exact hh ((diagonal_commute_iff _ _).mp hey a c hn)
    change (Matrix.single i j (1 * ((form b n).c j : ℂ)) -
      Matrix.single j.rev i.rev (1 * ((form b n).c i : ℂ))) a c = 0
    by_cases h₁ : i = a ∧ j = c
    · rcases h₁ with ⟨rfl,rfl⟩; exact ht (Ne.symm hne)
    by_cases h₂ : j.rev = a ∧ i.rev = c
    · rcases h₂ with ⟨rfl,rfl⟩
      apply ht
      unfold d
      rw [lie_rev, lie_rev]
      exact fun he => hne (neg_injective he)
    simp [h₁,h₂]
  change X = 0
  apply Subtype.ext
  rw [hd]
  have hz : (fun i => (X : Mat b n ℂ) i i) = 0 := by
    funext i
    have h : d i = -d i := (adj_const d hadj i i.rev).trans (lie_rev b n X i)
    change d i = 0
    linear_combination h / 2
  rw [hz]
  exact Matrix.diagonal_zero

theorem bc_zeroGroup : (bcComplex b n).zeroGroup = ⊤ := by
  let := bc_connectedSpace b n
  refine eq_top_iff.mpr fun g _ =>
    (bcComplex b n).connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
      (bc_lieSplitComponent b n) ?_
  change g ∈ connectedComponent (1 : points b n ℂ)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

end
end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
