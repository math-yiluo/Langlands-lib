import Langlands.Endoscopy.Real.ProductRealRotationCentralizer
import Langlands.LinearAlgebra.ComplexOrthogonalMatrices

/-! # The special orthogonal centralizer of a plane sign matrix -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

variable {ι : Type*} (u : ι → ℤˣ)

abbrev PlaneMatrix (ι : Type*) := Matrix (ι × Bool) (ι × Bool) ℂ

/-- List the axes of the positive planes before those of the negative planes. -/
def blockAxes : (Pos u × Bool) ⊕ (Neg u × Bool) ≃ ι × Bool :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    ((Equiv.sumCompl (fun i => u i = 1)).prodCongr (Equiv.refl _))

/-- Place a pair of square matrices on the two diagonal blocks. -/
def assemble (p : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) : PlaneMatrix ι :=
  (fromBlocks p.1 0 0 p.2).submatrix (blockAxes u).symm (blockAxes u).symm

/-- Extract the two diagonal blocks. -/
def extract (A : PlaneMatrix ι) : PlaneMatrix (Pos u) × PlaneMatrix (Neg u) :=
  let B := A.submatrix (blockAxes u) (blockAxes u)
  (B.toBlocks₁₁,B.toBlocks₂₂)

theorem assemble_apply (p : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) (i j) :
    assemble u p (blockAxes u i) (blockAxes u j) = fromBlocks p.1 0 0 p.2 i j := by
  simp [assemble]

theorem extract_assemble (p : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) :
    extract u (assemble u p) = p := by
  apply Prod.ext <;> ext i j
  · exact assemble_apply u p (.inl i) (.inl j)
  · exact assemble_apply u p (.inr i) (.inr j)

theorem assemble_injective : Function.Injective (assemble u) :=
  Function.LeftInverse.injective (extract_assemble u)

theorem assemble_transpose (p : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) :
    (assemble u p)ᵀ = assemble u (p.1ᵀ,p.2ᵀ) := by
  change (fromBlocks p.1 0 0 p.2)ᵀ.submatrix _ _ = _
  rw [fromBlocks_transpose,transpose_zero,transpose_zero]
  rfl

theorem continuous_assemble : Continuous (assemble u) := by
  unfold assemble
  fun_prop

theorem continuous_extract : Continuous (extract u) := by
  apply Continuous.prodMk <;> exact continuous_matrix fun i j => continuous_id.matrix_elem _ _

variable [DecidableEq ι]

theorem assemble_one : assemble u 1 = 1 := by
  change (fromBlocks (1 : PlaneMatrix (Pos u)) 0 0 (1 : PlaneMatrix (Neg u))).submatrix _ _ = _
  rw [fromBlocks_one,submatrix_one_equiv]

theorem assemble_form : assemble u (axisForm (Pos u),axisForm (Neg u)) = axisForm ι := by
  ext i j
  obtain ⟨i,rfl⟩ := (blockAxes u).surjective i
  obtain ⟨j,rfl⟩ := (blockAxes u).surjective j
  rw [assemble_apply]
  rcases i with ⟨i,a⟩|⟨i,a⟩ <;> rcases j with ⟨j,b⟩|⟨j,b⟩
  · change (if (i,!a) = (j,b) then (1 : ℂ) else 0) =
      if (i.val,!a) = (j.val,b) then 1 else 0
    simp [Subtype.val_inj]
  · have hn : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
    change (0 : ℂ) = if (i.val,!a) = (j.val,b) then 1 else 0
    simp [hn]
  · have hn : i.val ≠ j.val := fun h => i.property (h.symm ▸ j.property)
    change (0 : ℂ) = if (i.val,!a) = (j.val,b) then 1 else 0
    simp [hn]
  · change (if (i,!a) = (j,b) then (1 : ℂ) else 0) =
      if (i.val,!a) = (j.val,b) then 1 else 0
    simp [Subtype.val_inj]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem assemble_mul (p q : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) :
    assemble u p * assemble u q = assemble u (p * q) := by
  unfold assemble
  rw [submatrix_mul_equiv,fromBlocks_multiply]
  simp

theorem det_assemble (p : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) :
    (assemble u p).det = p.1.det * p.2.det := by
  rw [assemble,det_submatrix_equiv_self,det_fromBlocks_zero₂₁]

theorem assemble_isometry_iff (p : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) :
    assemble u p ∈ matrixIsometries (axisForm ι) ↔
      p.1 ∈ matrixIsometries (axisForm (Pos u)) ∧ p.2 ∈ matrixIsometries (axisForm (Neg u)) := by
  change (assemble u p)ᵀ * axisForm ι * assemble u p = axisForm ι ↔ _
  rw [assemble_transpose,← assemble_form u,assemble_mul,assemble_mul,(assemble_injective u).eq_iff,
    Prod.mk.injEq]
  rfl

omit [DecidableEq ι] [Fintype ι] in
private theorem sign_inl (i : Pos u × Bool) :
    ((u (blockAxes u (.inl i)).1 : ℤ) : ℂ) = 1 := by
  change ((u i.1 : ℤ) : ℂ) = 1
  simp [i.1.property]

omit [DecidableEq ι] [Fintype ι] in
private theorem sign_inr (i : Neg u × Bool) :
    ((u (blockAxes u (.inr i)).1 : ℤ) : ℂ) = -1 := by
  change ((u i.1 : ℤ) : ℂ) = -1
  simp [Int.units_ne_iff_eq_neg.mp i.1.property]

theorem sign_commute_iff (A : PlaneMatrix ι) :
    signElement u * A = A * signElement u ↔ assemble u (extract u A) = A := by
  constructor
  · intro h
    ext i j
    obtain ⟨i,rfl⟩ := (blockAxes u).surjective i
    obtain ⟨j,rfl⟩ := (blockAxes u).surjective j
    have he := congrArg (fun B : PlaneMatrix ι => B (blockAxes u i) (blockAxes u j)) h
    rw [assemble_apply]
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · simp only [signElement,diagonal_mul,mul_diagonal,sign_inl,sign_inr,one_mul,mul_neg_one] at he
      exact (neg_eq_self.mp he.symm).symm
    · simp only [signElement,diagonal_mul,mul_diagonal,sign_inl,sign_inr,neg_one_mul,mul_one] at he
      exact (neg_eq_self.mp he).symm
    · rfl
  · intro h
    rw [← h]
    ext i j
    obtain ⟨i,rfl⟩ := (blockAxes u).surjective i
    obtain ⟨j,rfl⟩ := (blockAxes u).surjective j
    rw [signElement,diagonal_mul,mul_diagonal,assemble_apply]
    rcases i with i|i <;> rcases j with j|j <;> simp [sign_inl,sign_inr]

/-- The centralizer inside the special orthogonal group, in matrix coordinates. -/
def signGroup : Set (PlaneMatrix ι) :=
  {A | A ∈ properMatrices (axisForm ι) ∧ signElement u * A = A * signElement u}

theorem assemble_mem_signGroup (p : PlaneMatrix (Pos u) × PlaneMatrix (Neg u)) :
    assemble u p ∈ signGroup u ↔ p.1 ∈ matrixIsometries (axisForm (Pos u)) ∧
      p.2 ∈ matrixIsometries (axisForm (Neg u)) ∧ p.1.det * p.2.det = 1 := by
  simp only [signGroup,properMatrices,Set.mem_ofPred_eq,assemble_isometry_iff,det_assemble,
    sign_commute_iff,extract_assemble,and_true,and_assoc]

theorem signGroup_eq : signGroup u = assemble u ''
    {p | p.1 ∈ matrixIsometries (axisForm (Pos u)) ∧ p.2 ∈ matrixIsometries (axisForm (Neg u)) ∧
      p.1.det * p.2.det = 1} := by
  ext A
  constructor
  · intro hA
    have he := (sign_commute_iff u A).mp hA.2
    refine ⟨extract u A,(assemble_mem_signGroup u _).mp ?_,he⟩
    rwa [he]
  · rintro ⟨p,hp,rfl⟩
    exact (assemble_mem_signGroup u p).mpr hp

theorem axisForm_component : connectedComponentIn (matrixIsometries (axisForm ι)) 1 =
    properMatrices (axisForm ι) := by
  apply component_matrixIsometries _ axisForm_symm
  intro h
  have he := congrArg Matrix.det (axisForm_square (ι := ι))
  simp [Matrix.det_mul,h] at he

/-- On the identity component, each determinant is separately one. -/
theorem signGroup_component : connectedComponentIn (signGroup u) 1 =
    assemble u '' (properMatrices (axisForm (Pos u)) ×ˢ properMatrices (axisForm (Neg u))) := by
  have idmem : (1 : PlaneMatrix ι) ∈ signGroup u :=
    ⟨⟨one_mem_matrixIsometries _,det_one⟩,by simp⟩
  have h1 : extract u 1 = 1 := by rw [← assemble_one u,extract_assemble]
  have hmap : Set.MapsTo (extract u) (signGroup u)
      (matrixIsometries (axisForm (Pos u)) ×ˢ matrixIsometries (axisForm (Neg u))) := by
    intro A hA
    have ha := (assemble_mem_signGroup u (extract u A)).mp
      (by rwa [(sign_commute_iff u A).mp hA.2])
    exact ⟨ha.1,ha.2.1⟩
  rw [← axisForm_component,← axisForm_component]
  apply Set.Subset.antisymm
  · intro A hA
    have hl : Set.MapsTo (fun B => (extract u B).1) (signGroup u)
        (matrixIsometries (axisForm (Pos u))) := fun _ h => (hmap h).1
    have hr : Set.MapsTo (fun B => (extract u B).2) (signGroup u)
        (matrixIsometries (axisForm (Neg u))) := fun _ h => (hmap h).2
    have hL := connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.mp hl)
      ((continuous_extract u).fst.continuousOn.mapsTo_connectedComponentIn idmem hA)
    have hR := connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.mp hr)
      ((continuous_extract u).snd.continuousOn.mapsTo_connectedComponentIn idmem hA)
    rw [h1] at hL hR
    exact ⟨extract u A,⟨hL,hR⟩,(sign_commute_iff u A).mp
      (show A ∈ signGroup u from connectedComponentIn_subset _ _ hA).2⟩
  · apply IsPreconnected.subset_connectedComponentIn
    · exact (isPreconnected_connectedComponentIn.prod isPreconnected_connectedComponentIn).image _
        (continuous_assemble u).continuousOn
    · exact ⟨1,⟨mem_connectedComponentIn (one_mem_matrixIsometries _),
        mem_connectedComponentIn (one_mem_matrixIsometries _)⟩,assemble_one u⟩
    · rw [axisForm_component,axisForm_component]
      rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
      exact (assemble_mem_signGroup u p).mpr ⟨hp.1,hq.1,by rw [hp.2,hq.2,mul_one]⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
