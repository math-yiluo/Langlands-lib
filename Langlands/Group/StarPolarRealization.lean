import Langlands.Group.StarPolarIwasawa
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Star-closed polar realizations: complexification and block sums -/

noncomputable section

set_option autoImplicit false

open Matrix Topology
open scoped ComplexOrder MatrixOrder

namespace Langlands.Group.StarPolarCyclic

section ToComplex

variable {k : Type*} [RCLike k]

/-- The embedding `z ↦ re z + i · im z` of an `RCLike` field into `ℂ`. -/
def rclikeToComplex : k →+* ℂ where
  toFun z := (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I
  map_one' := by simp
  map_mul' z w := by
    apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
  map_zero' := by simp
  map_add' z w := by
    apply Complex.ext <;> simp

theorem rclikeToComplex_apply (z : k) :
    rclikeToComplex z = (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I := rfl

theorem rclikeToComplex_star (z : k) : rclikeToComplex (star z) = star (rclikeToComplex z) := by
  apply Complex.ext <;> simp [rclikeToComplex_apply]

/-- A continuous left inverse of `rclikeToComplex`. -/
def complexToRCLike (w : ℂ) : k := (w.re : k) + (w.im : k) * RCLike.I

theorem complexToRCLike_rclikeToComplex (z : k) :
    complexToRCLike (rclikeToComplex z) = z := by
  simp only [complexToRCLike, rclikeToComplex_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add]
  exact RCLike.re_add_im z

theorem continuous_rclikeToComplex : Continuous (rclikeToComplex : k → ℂ) :=
  (Complex.continuous_ofReal.comp RCLike.continuous_re).add
    ((Complex.continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)

theorem continuous_complexToRCLike : Continuous (complexToRCLike : ℂ → k) :=
  (RCLike.continuous_ofReal.comp Complex.continuous_re).add
    ((RCLike.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)

theorem isClosedEmbedding_rclikeToComplex : IsClosedEmbedding (rclikeToComplex : k → ℂ) :=
  Function.LeftInverse.isClosedEmbedding complexToRCLike_rclikeToComplex
    continuous_complexToRCLike continuous_rclikeToComplex

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem conjTranspose_map_rclikeToComplex (A : Matrix n n k) :
    Aᴴ.map rclikeToComplex = (A.map rclikeToComplex)ᴴ :=
  conjTranspose_map _ fun z => rclikeToComplex_star z

theorem map_rclikeToComplex_mem_unitaryGroup {U : Matrix n n k} (hU : U ∈ unitaryGroup n k) :
    U.map rclikeToComplex ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  rw [star_eq_conjTranspose, ← conjTranspose_map_rclikeToComplex, ← Matrix.map_mul,
    ← star_eq_conjTranspose, hU, Matrix.map_one _ (map_zero _) (map_one _)]

/-- A positive definite matrix is `star b * b` for some matrix `b`. -/
theorem exists_eq_star_mul_self_of_posDef {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.PosDef) : ∃ b : Matrix n n 𝕜, A = star b * b :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg

theorem posDef_map_rclikeToComplex {A : Matrix n n k} (hA : A.PosDef) :
    (A.map rclikeToComplex).PosDef := by
  obtain ⟨b, hb⟩ := exists_eq_star_mul_self_of_posDef hA
  have h1 : A.map rclikeToComplex = (b.map rclikeToComplex)ᴴ * b.map rclikeToComplex := by
    rw [hb, Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map_rclikeToComplex]
  have hu : IsUnit (A.map rclikeToComplex) := by
    rw [isUnit_iff_isUnit_det]
    have hdet : (A.map rclikeToComplex).det = rclikeToComplex A.det :=
      (RingHom.map_det rclikeToComplex A).symm
    rw [hdet]
    exact ((isUnit_iff_isUnit_det A).mp hA.isUnit).map _
  rw [h1] at hu ⊢
  exact (posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr hu

end ToComplex

section Complexify

variable {k : Type*} [RCLike k] {X : Type*} [Group X] {d : ℕ}
  (f : X →* GL (Fin d) k)

/-- The complex matrices of a representation `f : X →* GL (Fin d) k`, `k` real or complex. -/
def complexMatrixHom : X →* Matrix (Fin d) (Fin d) ℂ :=
  ((RingHom.mapMatrix rclikeToComplex).toMonoidHom.comp (Units.coeHom _)).comp f

theorem complexMatrixHom_apply (x : X) :
    complexMatrixHom f x = (f x : Matrix (Fin d) (Fin d) k).map rclikeToComplex := rfl

theorem complexMatrixHom_mul_inv (x : X) : complexMatrixHom f x * complexMatrixHom f x⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem isUnit_complexMatrixHom (x : X) : IsUnit (complexMatrixHom f x) :=
  IsUnit.of_mul_eq_one _ (complexMatrixHom_mul_inv f x)

variable [TopologicalSpace X]

open scoped Matrix.Norms.Operator in
theorem isEmbedding_val_comp (hf : IsClosedEmbedding f) :
    IsEmbedding fun x => (f x : Matrix (Fin d) (Fin d) k) :=
  Units.isOpenEmbedding_val.isEmbedding.comp hf.isEmbedding

open scoped Matrix.Norms.Operator in
/-- An invertible matrix in the closure of the image of a closed embedding into `GL` lies in
the image. -/
theorem mem_range_of_mem_closure (hf : IsClosedEmbedding f) {b : Matrix (Fin d) (Fin d) k}
    (hb : b ∈ closure (Set.range fun x => (f x : Matrix (Fin d) (Fin d) k))) (hu : IsUnit b) :
    ∃ x, (f x : Matrix (Fin d) (Fin d) k) = b := by
  obtain ⟨u, rfl⟩ := hu
  have hval : IsOpenEmbedding (Units.val : GL (Fin d) k → Matrix (Fin d) (Fin d) k) :=
    Units.isOpenEmbedding_val
  have hr : (Set.range fun x => (f x : Matrix (Fin d) (Fin d) k)) =
      Units.val '' Set.range f := by
    rw [← Set.range_comp]
    rfl
  rw [hr] at hb
  have hmem : u ∈ Units.val ⁻¹' closure (Units.val '' Set.range f) := hb
  rw [hval.isOpenMap.preimage_closure_eq_closure_preimage hval.continuous,
    Set.preimage_image_eq _ Units.val_injective, hf.isClosed_range.closure_eq] at hmem
  obtain ⟨x, rfl⟩ := hmem
  exact ⟨x, rfl⟩

theorem isEmbedding_complexMatrixHom (hf : IsClosedEmbedding f) :
    IsEmbedding (complexMatrixHom f) :=
  (isClosedEmbedding_rclikeToComplex.matrix_map).isEmbedding.comp (isEmbedding_val_comp f hf)

/-- **Complexified star-closed polar realization.** A closed embedding `f : X →* GL (Fin d) k`
whose image is stable under conjugate transpose and has the polar property gives a star-closed
polar group of complex matrices. -/
theorem isStarPolar_range_complexMatrixHom (hf : IsClosedEmbedding f)
    (hstar : ∀ x, ∃ y, f y = star (f x))
    (hpolar : ∀ x, ∃ a, (f a : Matrix (Fin d) (Fin d) k) ∈ unitaryGroup (Fin d) k ∧
      (f (x * a⁻¹) : Matrix (Fin d) (Fin d) k).PosDef) :
    IsStarPolar (Set.range (complexMatrixHom f)) where
  one_mem := ⟨1, map_one _⟩
  mul_mem := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ x y⟩
  isUnit := by
    rintro _ ⟨x, rfl⟩
    exact isUnit_complexMatrixHom f x
  inv_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x⁻¹, (Matrix.inv_eq_right_inv (complexMatrixHom_mul_inv f x)).symm⟩
  star_mem := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hstar x
    refine ⟨y, ?_⟩
    rw [complexMatrixHom_apply, complexMatrixHom_apply, hy, Units.coe_star, star_eq_conjTranspose,
      star_eq_conjTranspose, conjTranspose_map_rclikeToComplex]
  closed := by
    intro a ha hu
    have hcl : IsClosedEmbedding (fun M : Matrix (Fin d) (Fin d) k => M.map rclikeToComplex) :=
      isClosedEmbedding_rclikeToComplex.matrix_map
    have hr : Set.range (complexMatrixHom f) =
        (fun M : Matrix (Fin d) (Fin d) k => M.map rclikeToComplex) ''
          Set.range fun x => (f x : Matrix (Fin d) (Fin d) k) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, hcl.closure_image_eq] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hbu : IsUnit b := by
      rw [isUnit_iff_isUnit_det] at hu ⊢
      have hdet : (b.map rclikeToComplex).det = rclikeToComplex b.det :=
        (RingHom.map_det rclikeToComplex b).symm
      rw [hdet, isUnit_iff_ne_zero] at hu
      rw [isUnit_iff_ne_zero]
      intro h0
      exact hu (by rw [h0, map_zero])
    obtain ⟨x, hx⟩ := mem_range_of_mem_closure f hf hb hbu
    exact ⟨x, by rw [complexMatrixHom_apply, hx]⟩
  polar := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, hpos⟩ := hpolar x
    have hU : complexMatrixHom f a ∈ unitaryGroup (Fin d) ℂ :=
      map_rclikeToComplex_mem_unitaryGroup ha
    refine ⟨complexMatrixHom f a, ⟨a, rfl⟩, hU, ?_⟩
    have hs : star (complexMatrixHom f a) = complexMatrixHom f a⁻¹ := by
      calc star (complexMatrixHom f a)
          = star (complexMatrixHom f a) * (complexMatrixHom f a * complexMatrixHom f a⁻¹) := by
            rw [complexMatrixHom_mul_inv, mul_one]
        _ = complexMatrixHom f a⁻¹ := by
            rw [← mul_assoc, mem_unitaryGroup_iff'.mp hU, one_mul]
    rw [hs, ← map_mul, complexMatrixHom_apply]
    exact posDef_map_rclikeToComplex hpos

end Complexify

section Block

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {X : V → Type*}
  [∀ v, Group (X v)] (φ : ∀ v, X v →* Matrix (Fin (d v)) (Fin (d v)) ℂ)

/-- The block-diagonal sum of a finite family of matrix representations, on the product. -/
def blockHom : (∀ v, X v) →* Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) ℂ :=
  (blockDiagonal'RingHom (fun v => Fin (d v)) ℂ).toMonoidHom.comp
    (MonoidHom.pi fun v => (φ v).comp (Pi.evalMonoidHom X v))

theorem blockHom_apply (x : ∀ v, X v) : blockHom φ x = blockDiagonal' fun v => φ v (x v) := rfl

theorem blockDiag'_mul_blockDiagonal' {m : V → Type*} [∀ v, Fintype (m v)]
    [∀ v, DecidableEq (m v)] (c : Matrix (Σ v, m v) (Σ v, m v) ℂ)
    (A : ∀ v, Matrix (m v) (m v) ℂ) (v : V) :
    blockDiag' (c * blockDiagonal' A) v = blockDiag' c v * A v := by
  ext i j
  simp only [blockDiag'_apply, mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single v]
  · simp [blockDiagonal'_apply_eq]
  · intro w _ hw
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ hw, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ v) h

theorem isUnit_of_isUnit_blockDiagonal' {m : V → Type*} [∀ v, Fintype (m v)]
    [∀ v, DecidableEq (m v)] {A : ∀ v, Matrix (m v) (m v) ℂ}
    (h : IsUnit (blockDiagonal' A)) (v : V) : IsUnit (A v) := by
  have h1 : (blockDiagonal' A)⁻¹ * blockDiagonal' A = 1 := Matrix.nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp h)
  have h2 := congrArg (fun M => blockDiag' M v) h1
  simp only [blockDiag'_mul_blockDiagonal'] at h2
  rw [← blockDiagonal'_one, blockDiag'_blockDiagonal', Pi.one_apply] at h2
  exact IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp h2)

theorem posDef_blockDiagonal' {m : V → Type*} [∀ v, Fintype (m v)]
    [∀ v, DecidableEq (m v)] {P : ∀ v, Matrix (m v) (m v) ℂ} (hP : ∀ v, (P v).PosDef) :
    (blockDiagonal' P).PosDef := by
  choose b hb using fun v => exists_eq_star_mul_self_of_posDef (hP v)
  have h1 : blockDiagonal' P = (blockDiagonal' b)ᴴ * blockDiagonal' b := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    congr 1
    funext v
    rw [hb v, star_eq_conjTranspose]
  have hu : IsUnit (blockDiagonal' P) := by
    refine IsUnit.of_mul_eq_one (blockDiagonal' fun v => (P v)⁻¹) ?_
    rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    congr 1
    funext v
    exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hP v).isUnit)
  rw [h1] at hu ⊢
  exact (posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr hu

theorem blockHom_mul_inv (x : ∀ v, X v) : blockHom φ x * blockHom φ x⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- **Block sums of star-closed polar groups.** -/
theorem isStarPolar_range_blockHom (hφ : ∀ v, IsStarPolar (Set.range (φ v))) :
    IsStarPolar (Set.range (blockHom φ)) where
  one_mem := ⟨1, map_one _⟩
  mul_mem := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ x y⟩
  isUnit := by
    rintro _ ⟨x, rfl⟩
    exact IsUnit.of_mul_eq_one _ (blockHom_mul_inv φ x)
  inv_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x⁻¹, (Matrix.inv_eq_right_inv (blockHom_mul_inv φ x)).symm⟩
  star_mem := by
    rintro _ ⟨x, rfl⟩
    choose y hy using fun v => (hφ v).star_mem (Set.mem_range_self (x v))
    refine ⟨y, ?_⟩
    rw [blockHom_apply, blockHom_apply, star_eq_conjTranspose, blockDiagonal'_conjTranspose]
    congr 1
    funext v
    rw [hy v, star_eq_conjTranspose]
  closed := by
    intro a ha hu
    have hsub : Set.range (blockHom φ) ⊆ {M | blockDiagonal' (blockDiag' M) = M} := by
      rintro _ ⟨x, rfl⟩
      simp only [Set.mem_ofPred_eq, blockHom_apply, blockDiag'_blockDiagonal']
    have hclosed : IsClosed {M : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) ℂ |
        blockDiagonal' (blockDiag' M) = M} :=
      isClosed_eq (continuous_id.matrix_blockDiag'.matrix_blockDiagonal') continuous_id
    have hab : blockDiagonal' (blockDiag' a) = a := hclosed.closure_subset_iff.mpr hsub ha
    have hv : ∀ v, ∃ y, φ v y = blockDiag' a v := by
      intro v
      refine (hφ v).closed ?_ ?_
      · refine map_mem_closure (f := fun M : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) ℂ =>
          blockDiag' M v) ((continuous_apply v).comp continuous_id.matrix_blockDiag') ha ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨x v, by simp [blockHom_apply, blockDiag'_blockDiagonal']⟩
      · rw [← hab] at hu
        exact isUnit_of_isUnit_blockDiagonal' hu v
    choose y hy using hv
    refine ⟨y, ?_⟩
    rw [blockHom_apply, ← hab]
    congr 1
    funext v
    exact hy v
  polar := by
    rintro _ ⟨x, rfl⟩
    choose K hK using fun v => (hφ v).polar (Set.mem_range_self (x v))
    choose b hb using fun v => (hK v).1
    have hUv : ∀ v, φ v (b v) ∈ unitaryGroup (Fin (d v)) ℂ := fun v => hb v ▸ (hK v).2.1
    refine ⟨blockHom φ b, ⟨b, rfl⟩, ?_, ?_⟩
    · rw [mem_unitaryGroup_iff, blockHom_apply, star_eq_conjTranspose,
        blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
      congr 1
      funext v
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.mp (hUv v)
    · rw [blockHom_apply, blockHom_apply, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
        ← blockDiagonal'_mul]
      refine posDef_blockDiagonal' fun v => ?_
      rw [← star_eq_conjTranspose, hb v]
      exact (hK v).2.2

variable [∀ v, TopologicalSpace (X v)]

theorem isEmbedding_blockHom (hφ : ∀ v, IsEmbedding (φ v)) : IsEmbedding (blockHom φ) := by
  have hb : IsEmbedding (blockDiagonal' : (∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ) →
      Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) ℂ) :=
    Function.LeftInverse.isEmbedding (f := blockDiag') blockDiag'_blockDiagonal'
      continuous_id.matrix_blockDiag' continuous_id.matrix_blockDiagonal'
  exact hb.comp (IsEmbedding.piMap hφ)

end Block

end Langlands.Group.StarPolarCyclic
