import Langlands.GroupScheme.Examples.HermitianRootCocharacter
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # Diagonal rational points of the weighted Hermitian `SU_3` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

open SU3Root
open SU3Root.SchemeModel (baseAffineTest rationalCoefficientEquiv)

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {H : DiagonalForm (fieldInvolution k L) Unit}

local notation "σ" => conjugation k L

/-! ### Diagonal isometries -/

/-- The relations satisfied by the entries of a diagonal isometry of the Hermitian form with a
hyperbolic plane and middle coefficient `-H.weight ()`: `σ(d₁) d₃ = 1` and `σ(d₂) d₂ = 1`. -/
theorem diagonal_preservesForm_relations (hH : H.weight () ≠ 0) {d : Index Unit → L}
    (hd : PreservesForm H (Matrix.diagonal d)) :
    σ (d (Sum.inl ())) * d (Sum.inr (Sum.inr ())) = 1 ∧
      σ (d (Sum.inr (Sum.inl ()))) * d (Sum.inr (Sum.inl ())) = 1 := by
  unfold PreservesForm at hd
  have h1 := congrArg (fun M : Matrix (Index Unit) (Index Unit) L =>
    M (Sum.inl ()) (Sum.inr (Sum.inr ()))) hd
  have h2 := congrArg (fun M : Matrix (Index Unit) (Index Unit) L =>
    M (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inl ()))) hd
  simp [conjugateTranspose, gram, Matrix.fromBlocks, Matrix.mul_apply,
    Matrix.diagonal_apply] at h1 h2
  refine ⟨h1, ?_⟩
  have h2' : (σ (d (Sum.inr (Sum.inl ()))) * d (Sum.inr (Sum.inl ())) - 1) * H.weight () = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h2' with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hH

/-- A diagonal matrix with entries `σ(x)⁻¹, σ(x) x⁻¹, x` preserves the form. -/
theorem diagonal_torus_preservesForm (x : L) (hx : x ≠ 0) :
    PreservesForm H (Matrix.diagonal (Sum.elim (fun _ => (σ x)⁻¹)
      (Sum.elim (fun _ => σ x * x⁻¹) (fun _ => x)))) := by
  have hσ : σ x ≠ 0 := (map_ne_zero (σ)).mpr hx
  have hσσ : σ (σ x) = x := conjugation_involutive k L x
  unfold PreservesForm
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [conjugateTranspose, gram, Matrix.fromBlocks, Matrix.mul_apply,
      Matrix.diagonal_apply, map_inv₀, hσσ, hx, hσ, mul_comm]
  field_simp

/-- **Diagonal isometries conjugate into their inverse.** If `d` is the diagonal of an isometry
of the Hermitian form with a hyperbolic plane and middle coefficient `-H.weight ()` and `d a d₃ = 1` for some index `a`, then the last entry `d₃` is
fixed by the conjugation or has `σ(d₃) d₃ = 1`. -/
theorem last_conj_of_mul_last_eq_one (hH : H.weight () ≠ 0) {d : Index Unit → L}
    (hd : PreservesForm H (Matrix.diagonal d)) (a : Index Unit)
    (ha : d a * d (Sum.inr (Sum.inr ())) = 1) :
    σ (d (Sum.inr (Sum.inr ()))) = d (Sum.inr (Sum.inr ())) ∨
      σ (d (Sum.inr (Sum.inr ()))) * d (Sum.inr (Sum.inr ())) = 1 := by
  obtain ⟨h1, h2⟩ := diagonal_preservesForm_relations hH hd
  have hl : d (Sum.inr (Sum.inr ())) ≠ 0 := right_ne_zero_of_mul_eq_one ha
  rcases a with ⟨⟩ | ⟨⟩ | ⟨⟩
  · left
    have hf : σ (d (Sum.inl ())) = d (Sum.inl ()) := mul_right_cancel₀ hl (h1.trans ha.symm)
    have hf0 : d (Sum.inl ()) ≠ 0 := left_ne_zero_of_mul_eq_one ha
    have hb := congrArg σ ha
    rw [map_mul, map_one, hf] at hb
    exact mul_left_cancel₀ hf0 (hb.trans ha.symm)
  · right
    calc σ (d (Sum.inr (Sum.inr ()))) * d (Sum.inr (Sum.inr ())) =
        σ (d (Sum.inr (Sum.inr ()))) * d (Sum.inr (Sum.inr ())) *
          (σ (d (Sum.inr (Sum.inl ()))) * d (Sum.inr (Sum.inl ()))) := by rw [h2, mul_one]
      _ = σ (d (Sum.inr (Sum.inl ())) * d (Sum.inr (Sum.inr ()))) *
          (d (Sum.inr (Sum.inl ())) * d (Sum.inr (Sum.inr ()))) := by rw [map_mul]; ring
      _ = 1 := by rw [ha, map_one, one_mul]
  · left
    rcases mul_self_eq_one_iff.mp ha with h | h <;> rw [h] <;> simp

variable (k L H)
variable (w : Unit → Lˣ) (hw : ∀ i, (w i : L) = H.weight i)

/-- The matrix over `L` of a rational point of the weighted Hermitian group scheme. -/
abbrev rationalMatrix (P : rationalPoints (groupScheme k L H w hw)) :
    Matrix (Index Unit) (Index Unit) L :=
  ((rationalMatrixEquiv k L H w hw P).1 : Matrix (Index Unit) (Index Unit) L)

variable {k L H w hw}

theorem weight_ne_zero (hw : ∀ i, (w i : L) = H.weight i) : H.weight () ≠ 0 := by
  rw [← hw ()]
  exact (w ()).ne_zero

/-- **Diagonal points conjugated into their inverse.** If the matrix of `P` is diagonal and
`P N P = N`, then `d_a d₃ = 1` for some index `a`, where `d` is the diagonal of `P`: some entry
in the last column of the matrix of `N` is nonzero. -/
theorem exists_mul_last_eq_one {P N : rationalPoints (groupScheme k L H w hw)}
    (hP : rationalMatrix k L H w hw P =
      Matrix.diagonal fun a => rationalMatrix k L H w hw P a a)
    (h : P * N * P = N) :
    ∃ a, rationalMatrix k L H w hw P a a *
      rationalMatrix k L H w hw P (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = 1 := by
  set d := fun a => rationalMatrix k L H w hw P a a
  set A := rationalMatrix k L H w hw N
  have hm : Matrix.diagonal d * A * Matrix.diagonal d = A := by
    have h' := congrArg (fun Q => rationalMatrix k L H w hw Q) h
    simp only [rationalMatrix, map_mul, Subgroup.coe_mul, Units.val_mul] at h'
    rwa [← rationalMatrix, ← rationalMatrix, hP] at h'
  have hcol : ∃ a, A a (Sum.inr (Sum.inr ())) ≠ 0 := by
    by_contra hne
    push Not at hne
    have hinv := congrArg (fun M : Matrix (Index Unit) (Index Unit) L =>
      M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())))
      ((rationalMatrixEquiv k L H w hw N).1.inv_mul)
    simp [Matrix.mul_apply, hne, A] at hinv
  obtain ⟨a, ha⟩ := hcol
  refine ⟨a, ?_⟩
  have he := congrArg (fun M : Matrix (Index Unit) (Index Unit) L =>
    M a (Sum.inr (Sum.inr ()))) hm
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have he' : (d a * d (Sum.inr (Sum.inr ())) - 1) * A a (Sum.inr (Sum.inr ())) = 0 := by
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right ha)

/-! ### Diagonal points centralize the split torus -/

/-- The morphism from a test over `Spec k` to the base affine test. -/
def baseTestMap {V : Over (Spec (CommRingCat.of k))} (a : V ⟶ Over.mk (𝟙 _)) :
    V ⟶ baseAffineTest k :=
  Over.homMk a.left (by
    change a.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = V.hom
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    simpa using Over.w a)

theorem comp_eq_baseTestMap_comp {V : Over (Spec (CommRingCat.of k))}
    (a : V ⟶ Over.mk (𝟙 _)) (P : rationalPoints (groupScheme k L H w hw)) :
    a ≫ P = baseTestMap a ≫ GaloisPointComparison.rationalCoeffEquiv k _ P := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, GaloisPointComparison.rationalCoeffEquiv_left]
  rfl

theorem pointsEquiv_rationalCoeffEquiv (P : rationalPoints (groupScheme k L H w hw)) :
    ((pointsEquiv k L H w hw (baseAffineTest k)
        (GaloisPointComparison.rationalCoeffEquiv k _ P)).1 :
          Matrix (Index Unit) (Index Unit) _) =
      (rationalMatrix k L H w hw P).map (rationalCoefficientEquiv k L).symm := by
  have hR : rationalMatrix k L H w hw P =
      ((pointsEquiv k L H w hw (baseAffineTest k)
        (GaloisPointComparison.rationalCoeffEquiv k _ P)).1 :
          Matrix (Index Unit) (Index Unit) _).map (rationalCoefficientEquiv k L) := by
    unfold rationalMatrix rationalMatrixEquiv
    simp only [MulEquiv.trans_apply]
    rw [specialUnitaryRingEquiv_val]
    rfl
  rw [hR]
  ext a b
  simp

/-- **Diagonal points centralize the split torus.** A rational point whose matrix is diagonal
lies in the centralizer of the split diagonal cocharacter `t ↦ diag(t, 1, t⁻¹)`. -/
theorem mem_torusCentralizer_of_diagonal (P : rationalPoints (groupScheme k L H w hw))
    (hP : rationalMatrix k L H w hw P =
      Matrix.diagonal fun a => rationalMatrix k L H w hw P a a) :
    P ∈ (torusCentralizer (cocharacter k L H w hw)).carrier (Over.mk (𝟙 _)) := by
  intro V a t
  change (a ≫ P) * (t ≫ (cocharacter k L H w hw).hom.hom) =
    (t ≫ (cocharacter k L H w hw).hom.hom) * (a ≫ P)
  apply (pointsEquiv k L H w hw V).injective
  rw [map_mul, map_mul]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [comp_eq_baseTestMap_comp a P, pointsEquiv_naturality, pointsEquiv_cocharacter_val,
    pointsEquiv_rationalCoeffEquiv, hP, Matrix.diagonal_map (map_zero _),
    Matrix.diagonal_map (map_zero _), diagonalMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-! ### The torus points `diag(σ(x)⁻¹, σ(x) x⁻¹, x)` -/

variable (k) in
/-- The invertible diagonal matrix `diag(σ(x)⁻¹, σ(x) x⁻¹, x)`. -/
def torusUnit (x : Lˣ) : Matrix.GeneralLinearGroup (Index Unit) L where
  val := Matrix.diagonal (Sum.elim (fun _ => (σ (x : L))⁻¹)
    (Sum.elim (fun _ => σ (x : L) * (x : L)⁻¹) (fun _ => (x : L))))
  inv := Matrix.diagonal (Sum.elim (fun _ => σ (x : L))
    (Sum.elim (fun _ => (x : L) * (σ (x : L))⁻¹) (fun _ => (x : L)⁻¹)))
  val_inv := by
    have hx := x.ne_zero
    have hσ : σ (x : L) ≠ 0 := (map_ne_zero (σ)).mpr hx
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases i with i | i | i <;> simp [hx, hσ]
    field_simp
  inv_val := by
    have hx := x.ne_zero
    have hσ : σ (x : L) ≠ 0 := (map_ne_zero (σ)).mpr hx
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases i with i | i | i <;> simp [hx, hσ]
    field_simp

theorem torusUnit_mem (x : Lˣ) : torusUnit k x ∈ specialUnitarySubgroup H := by
  refine ⟨diagonal_torus_preservesForm (H := H) (x : L) x.ne_zero, ?_⟩
  have hx := x.ne_zero
  have hσ : σ (x : L) ≠ 0 := (map_ne_zero (σ)).mpr hx
  apply Units.ext
  change (Matrix.diagonal _).det = 1
  rw [Matrix.det_diagonal]
  simp [Fintype.prod_sum_type, hx, hσ]

variable (k L H w hw) in
/-- The rational point of the weighted Hermitian `SU_3` with matrix
`diag(σ(x)⁻¹, σ(x) x⁻¹, x)`. -/
def torusPoint (x : Lˣ) : rationalPoints (groupScheme k L H w hw) :=
  (rationalMatrixEquiv k L H w hw).symm ⟨torusUnit k x, torusUnit_mem x⟩

theorem rationalMatrix_torusPoint (x : Lˣ) :
    rationalMatrix k L H w hw (torusPoint k L H w hw x) =
      Matrix.diagonal (Sum.elim (fun _ => (σ (x : L))⁻¹)
        (Sum.elim (fun _ => σ (x : L) * (x : L)⁻¹) (fun _ => (x : L)))) := by
  unfold rationalMatrix torusPoint
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- The torus points centralize the split diagonal cocharacter. -/
theorem torusPoint_mem_torusCentralizer (x : Lˣ) :
    torusPoint k L H w hw x ∈
      (torusCentralizer (cocharacter k L H w hw)).carrier (Over.mk (𝟙 _)) := by
  apply mem_torusCentralizer_of_diagonal
  rw [rationalMatrix_torusPoint]
  ext a b
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp

end Langlands.GroupScheme.HermitianRoot.SchemeModel
