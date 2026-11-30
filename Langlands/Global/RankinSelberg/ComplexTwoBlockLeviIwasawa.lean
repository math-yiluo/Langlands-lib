import Langlands.Global.Factors.ArchimedeanTwoBlockOpenCell
import Langlands.Global.Factors.TwoBlockJacquetHeight
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension

/-! # Block Iwasawa coordinates on `GL_N(ℂ)`

For `N = r + t + 2` and the two-block parabolic `P = MU` of `GL_N(ℂ)`, this module describes the
unitary Iwasawa factor `κ̂(g)` (`phaseOrthPart`) on block products, introduces the upper
triangular factor `b(g) = g κ̂(g)⁻¹` and its Levi part `m(g)`, and computes Shahidi's height on
`g` through `m(g)`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockLeviIwasawa

open Langlands.Archimedean (unitaryCompact)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseOrthPart phaseOrthPart_iwasawa
  phaseMatrix phaseMatrix_val)
open Langlands.Archimedean.ComplexGramFormula (isUpperTriangular_diagonal_mul phaseUnit)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (heightPower leviModulus heightPower_mul
  leviModulus_mul mem_parabolic_of_isUpperTriangular normalizedAbs norm_det_eq_one_of_star_mul)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {r t : ℕ}

/-! ### Levi elements, block unitary elements and joined vectors -/

/-- The Levi element with blocks `x` and `y`. -/
def leviOf (x : Langlands.GeneralLinear (r + 1) ℂ) (y : Langlands.GeneralLinear (t + 1) ℂ) :
    (blockShape r t).Levi ℂ :=
  (Shahidi.twoBlockLeviEquiv (Nat.succ_pos r) (Nat.succ_pos t) ℂ).symm (x, y)

@[simp] theorem levi₁_leviOf (x : Langlands.GeneralLinear (r + 1) ℂ)
    (y : Langlands.GeneralLinear (t + 1) ℂ) : levi₁ (leviOf x y) = x := rfl

@[simp] theorem levi₂_leviOf (x : Langlands.GeneralLinear (r + 1) ℂ)
    (y : Langlands.GeneralLinear (t + 1) ℂ) : levi₂ (leviOf x y) = y := rfl

theorem leviOf_levi (m : (blockShape r t).Levi ℂ) : leviOf (levi₁ m) (levi₂ m) = m := by
  funext i
  have hi : (i : ℕ) < 2 := i.isLt
  have h : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  rcases h with h | h
  · obtain rfl : i = (0 : Fin 2) := Fin.ext h
    rfl
  · obtain rfl : i = (1 : Fin 2) := Fin.ext h
    rfl

theorem leviOf_mul (x x' : Langlands.GeneralLinear (r + 1) ℂ)
    (y y' : Langlands.GeneralLinear (t + 1) ℂ) :
    leviOf (x * x') (y * y') = leviOf x y * leviOf x' y' := by
  rw [← leviOf_levi (leviOf x y * leviOf x' y')]
  rfl

@[simp] theorem leviOf_one :
    leviOf (1 : Langlands.GeneralLinear (r + 1) ℂ) (1 : Langlands.GeneralLinear (t + 1) ℂ) = 1 := by
  rw [← leviOf_levi (1 : (blockShape r t).Levi ℂ)]
  rfl

theorem leviOf_inv (x : Langlands.GeneralLinear (r + 1) ℂ) (y : Langlands.GeneralLinear (t + 1) ℂ) :
    (leviOf x y)⁻¹ = leviOf x⁻¹ y⁻¹ := by
  rw [← leviOf_levi (leviOf x y)⁻¹]
  rfl

theorem levi₁_mul (m m' : (blockShape r t).Levi ℂ) : levi₁ (m * m') = levi₁ m * levi₁ m' := rfl

theorem levi₂_mul (m m' : (blockShape r t).Levi ℂ) : levi₂ (m * m') = levi₂ m * levi₂ m' := rfl

theorem leviOf_submatrix (x : Langlands.GeneralLinear (r + 1) ℂ)
    (y : Langlands.GeneralLinear (t + 1) ℂ) :
    (((blockShape r t).leviEmbedding ℂ (leviOf x y) : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ).submatrix (blockEquiv r t) (blockEquiv r t) =
      fromBlocks (x : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) 0 0
        (y : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) :=
  leviEmbedding_submatrix (leviOf x y)

/-- The block diagonal unitary element `diag(x, y)`. -/
def diagU (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    Matrix.unitaryGroup (Fin (r + t + 2)) ℂ :=
  ⟨((blockShape r t).leviEmbedding ℂ (leviOf (Unitary.toUnits x) (Unitary.toUnits y)) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    apply eq_of_submatrix_eq (blockEquiv r t) (blockEquiv r t)
    rw [star_eq_conjTranspose, ← submatrix_mul_equiv _ _ _ (blockEquiv r t),
      ← conjTranspose_submatrix, leviOf_submatrix, fromBlocks_conjTranspose, fromBlocks_multiply]
    have hx : (x : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) *
        (x : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp x.2
    have hy : (y : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) *
        (y : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp y.2
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [submatrix_one_equiv, ← fromBlocks_one]
    exact congrArg₂ (fun A D => fromBlocks A 0 0 D) hx hy⟩

@[simp] theorem toUnits_diagU (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    Unitary.toUnits (diagU x y) =
      (blockShape r t).leviEmbedding ℂ (leviOf (Unitary.toUnits x) (Unitary.toUnits y)) :=
  Units.ext rfl

theorem diagU_mul (x x' : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (y y' : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    diagU (x * x') (y * y') = diagU x y * diagU x' y' := by
  apply Unitary.toUnits_injective
  rw [map_mul, toUnits_diagU, toUnits_diagU, toUnits_diagU, map_mul, map_mul, leviOf_mul, map_mul]

@[simp] theorem diagU_one :
    diagU (1 : Matrix.unitaryGroup (Fin (r + 1)) ℂ) (1 : Matrix.unitaryGroup (Fin (t + 1)) ℂ) = 1 := by
  apply Unitary.toUnits_injective
  rw [toUnits_diagU, map_one, map_one, map_one, leviOf_one, map_one]

theorem diagU_submatrix (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    ((diagU x y : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ).submatrix (blockEquiv r t) (blockEquiv r t) =
      fromBlocks (x : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) 0 0
        (y : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) :=
  leviOf_submatrix (Unitary.toUnits x) (Unitary.toUnits y)

/-- The vector on `Fin (r + t + 2)` with blocks `a` and `b`. -/
def join {α : Type*} (a : Fin (r + 1) → α) (b : Fin (t + 1) → α) : Fin (r + t + 2) → α :=
  fun p => Sum.elim a b ((blockEquiv r t).symm p)

@[simp] theorem join_inl {α : Type*} (a : Fin (r + 1) → α) (b : Fin (t + 1) → α)
    (i : Fin (r + 1)) : join a b (blockEquiv r t (Sum.inl i)) = a i := by
  simp [join]

@[simp] theorem join_inr {α : Type*} (a : Fin (r + 1) → α) (b : Fin (t + 1) → α)
    (j : Fin (t + 1)) : join a b (blockEquiv r t (Sum.inr j)) = b j := by
  simp [join]

theorem join_comp_blockEquiv {α : Type*} (a : Fin (r + 1) → α) (b : Fin (t + 1) → α) :
    join a b ∘ blockEquiv r t = Sum.elim a b := by
  funext p
  rcases p with i | j <;> simp

theorem join_apply_comp {α β : Type*} (f : α → β) (a : Fin (r + 1) → α) (b : Fin (t + 1) → α)
    (p : Fin (r + t + 2)) : f (join a b p) = join (f ∘ a) (f ∘ b) p := by
  obtain ⟨p, rfl⟩ := (blockEquiv r t).surjective p
  rcases p with i | j <;> simp

theorem diagonal_join_submatrix (a : Fin (r + 1) → ℂ) (b : Fin (t + 1) → ℂ) :
    (Matrix.diagonal (join a b)).submatrix (blockEquiv r t) (blockEquiv r t) =
      fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b) := by
  rw [submatrix_diagonal_equiv, join_comp_blockEquiv, fromBlocks_diagonal]

theorem diagonalUnits_join (a : Fin (r + 1) → ℂˣ) (b : Fin (t + 1) → ℂˣ) :
    (GeneralLinear.Iwasawa.diagonalUnits (join a b) : Langlands.GeneralLinear (r + t + 2) ℂ) =
      (blockShape r t).leviEmbedding ℂ (leviOf (GeneralLinear.Iwasawa.diagonalUnits a)
        (GeneralLinear.Iwasawa.diagonalUnits b)) := by
  apply Units.ext
  apply eq_of_submatrix_eq (blockEquiv r t) (blockEquiv r t)
  rw [leviOf_submatrix, GeneralLinear.Iwasawa.diagonalUnits_val,
    GeneralLinear.Iwasawa.diagonalUnits_val, GeneralLinear.Iwasawa.diagonalUnits_val]
  have h : (fun p => ((join a b p : ℂˣ) : ℂ)) = join (fun i => (a i : ℂ)) (fun j => (b j : ℂ)) :=
    funext fun p => join_apply_comp (fun z : ℂˣ => (z : ℂ)) a b p
  rw [h, diagonal_join_submatrix]

theorem phaseMatrix_join (a : Fin (r + 1) → ℂˣ) (b : Fin (t + 1) → ℂˣ) :
    phaseMatrix (join a b) = diagU (phaseMatrix a) (phaseMatrix b) := by
  apply Subtype.ext
  apply eq_of_submatrix_eq (blockEquiv r t) (blockEquiv r t)
  rw [diagU_submatrix, phaseMatrix_val, phaseMatrix_val, phaseMatrix_val]
  have h : (fun p => ((phaseUnit (join a b p) : ℂˣ) : ℂ)) =
      join (fun i => ((phaseUnit (a i) : ℂˣ) : ℂ)) (fun j => ((phaseUnit (b j) : ℂˣ) : ℂ)) :=
    funext fun p => join_apply_comp (fun z : ℂˣ => ((phaseUnit z : ℂˣ) : ℂ)) a b p
  rw [h, diagonal_join_submatrix]

theorem leviOf_mem_upperUnipotent {u : Langlands.GeneralLinear (r + 1) ℂ}
    {v : Langlands.GeneralLinear (t + 1) ℂ} (hu : u ∈ Langlands.GeneralLinear.upperUnipotent (r + 1) ℂ)
    (hv : v ∈ Langlands.GeneralLinear.upperUnipotent (t + 1) ℂ) :
    (blockShape r t).leviEmbedding ℂ (leviOf u v) ∈ Langlands.GeneralLinear.upperUnipotent (r + t + 2) ℂ := by
  have hentry : ∀ p q : Fin (r + 1) ⊕ Fin (t + 1),
      ((blockShape r t).leviEmbedding ℂ (leviOf u v) : Matrix (Fin (r + t + 2))
        (Fin (r + t + 2)) ℂ) (blockEquiv r t p) (blockEquiv r t q) =
      fromBlocks (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) 0 0
        (v : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) p q := fun p q => by
    rw [← leviOf_submatrix u v]
    rfl
  refine ⟨fun p q hqp => ?_, fun p => ?_⟩
  · obtain ⟨p, rfl⟩ := (blockEquiv r t).surjective p
    obtain ⟨q, rfl⟩ := (blockEquiv r t).surjective q
    rw [hentry]
    have hlt : ((blockEquiv r t q : Fin (r + t + 2)) : ℕ) < (blockEquiv r t p : Fin (r + t + 2)) := hqp
    rcases p with i | i <;> rcases q with j | j
    · exact hu.1 (show j < i from by simpa using hlt)
    · simp at hlt
      omega
    · rfl
    · exact hv.1 (show j < i from by simpa using hlt)
  · obtain ⟨p, rfl⟩ := (blockEquiv r t).surjective p
    change ((blockShape r t).leviEmbedding ℂ (leviOf u v) : Matrix (Fin (r + t + 2))
        (Fin (r + t + 2)) ℂ) (blockEquiv r t p) (blockEquiv r t p) = 1
    rw [hentry]
    rcases p with i | i
    · exact hu.2 i
    · exact hv.2 i

/-- Elements of the unipotent radical of `P` are upper unipotent. -/
theorem mem_upperUnipotent_of_mem_unipotentSubgroup {v : Langlands.GeneralLinear (r + t + 2) ℂ}
    (hv : v ∈ (blockShape r t).unipotentSubgroup ℂ) : v ∈ Langlands.GeneralLinear.upperUnipotent (r + t + 2) ℂ := by
  rw [GeneralLinear.BlockShape.mem_unipotentSubgroup_iff] at hv
  obtain ⟨hP, hd⟩ := hv
  have hd₀ : ∀ a b : Fin (r + 1), v (blockEquiv r t (Sum.inl a)) (blockEquiv r t (Sum.inl b)) =
      if a = b then 1 else 0 := fun a b => by
    rw [← blockShape_index_zero, ← blockShape_index_zero]
    exact hd (0 : Fin 2) a b
  have hd₁ : ∀ a b : Fin (t + 1), v (blockEquiv r t (Sum.inr a)) (blockEquiv r t (Sum.inr b)) =
      if a = b then 1 else 0 := fun a b => by
    rw [← blockShape_index_one, ← blockShape_index_one]
    exact hd (1 : Fin 2) a b
  have hlow := (mem_parabolic_iff v).mp hP
  refine ⟨fun p q hqp => ?_, fun p => ?_⟩
  · obtain ⟨p, rfl⟩ := (blockEquiv r t).surjective p
    obtain ⟨q, rfl⟩ := (blockEquiv r t).surjective q
    have hlt : ((blockEquiv r t q : Fin (r + t + 2)) : ℕ) < (blockEquiv r t p : Fin (r + t + 2)) := hqp
    rcases p with i | i <;> rcases q with j | j
    · change v _ _ = 0
      rw [hd₀, ite_eq_right_iff]
      rintro rfl
      simp at hlt
    · simp at hlt
      omega
    · exact hlow i j
    · change v _ _ = 0
      rw [hd₁, ite_eq_right_iff]
      rintro rfl
      simp at hlt
  · obtain ⟨p, rfl⟩ := (blockEquiv r t).surjective p
    rcases p with i | i
    · rw [hd₀, ite_eq_left_iff]
      intro h
      exact absurd rfl h
    · rw [hd₁, ite_eq_left_iff]
      intro h
      exact absurd rfl h

/-! ### The unitary Iwasawa factor -/

theorem phaseOrthPart_mul_unitary (g : Langlands.GeneralLinear (r + t + 2) ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    phaseOrthPart (g * Unitary.toUnits k) = phaseOrthPart g * k := by
  obtain ⟨a, u, k₀, hk₀, rfl⟩ :=
    Langlands.Archimedean.ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  have hk : k₀ * Unitary.toUnits k ∈ unitaryCompact ℂ (r + t + 2) :=
    (unitaryCompact ℂ (r + t + 2)).mul_mem hk₀ k.2
  rw [mul_assoc _ k₀, phaseOrthPart_iwasawa a u hk, phaseOrthPart_iwasawa a u hk₀, mul_assoc]
  congr 1

theorem phaseOrthPart_upper_mul {v : Langlands.GeneralLinear (r + t + 2) ℂ}
    (hv : v ∈ Langlands.GeneralLinear.upperUnipotent (r + t + 2) ℂ)
    (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    phaseOrthPart (v * g) = phaseOrthPart g := by
  obtain ⟨a, u, k₀, hk₀, rfl⟩ :=
    Langlands.Archimedean.ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  obtain ⟨u'', hu''⟩ := Langlands.Archimedean.ComplexPrincipalSeriesExtension.exists_iwasawa_mul
    (fun _ => 1) a ⟨v, hv⟩ u
  have h1 : (GeneralLinear.Iwasawa.diagonalUnits (fun _ : Fin (r + t + 2) => (1 : ℂˣ)) :
      Langlands.GeneralLinear (r + t + 2) ℂ) = 1 := map_one _
  have ha : (fun i => (1 : ℂˣ) * a i) = a := funext fun i => one_mul _
  rw [h1, one_mul, ha] at hu''
  have hu2 : v * (GeneralLinear.Iwasawa.diagonalUnits a *
      (u : Langlands.GeneralLinear (r + t + 2) ℂ)) =
      GeneralLinear.Iwasawa.diagonalUnits a * (u'' : Langlands.GeneralLinear (r + t + 2) ℂ) := hu''
  rw [← mul_assoc v, hu2, phaseOrthPart_iwasawa a u'' hk₀, phaseOrthPart_iwasawa a u hk₀]

/-- The Iwasawa decomposition with the unitary factor in `U(n)`. -/
theorem exists_iwasawa_toUnits {n : ℕ} (g : Langlands.GeneralLinear n ℂ) :
    ∃ (a : Fin n → ℂˣ) (u : Langlands.GeneralLinear.upperUnipotent n ℂ)
      (κ : Matrix.unitaryGroup (Fin n) ℂ),
      g = GeneralLinear.Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear n ℂ) *
        Unitary.toUnits κ := by
  obtain ⟨a, u, k, hk, h⟩ :=
    Langlands.Archimedean.ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  exact ⟨a, u, ⟨k.val, hk⟩, h.trans (congrArg _ (Units.ext rfl))⟩

theorem phaseOrthPart_iwasawa_toUnits {n : ℕ} (a : Fin n → ℂˣ)
    (u : Langlands.GeneralLinear.upperUnipotent n ℂ) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    phaseOrthPart (GeneralLinear.Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear n ℂ) *
      Unitary.toUnits κ) = phaseMatrix a * κ :=
  phaseOrthPart_iwasawa a u (k := Unitary.toUnits κ) κ.2

theorem phaseOrthPart_leviEmbedding_mul (m : (blockShape r t).Levi ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    phaseOrthPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k) =
      diagU (phaseOrthPart (levi₁ m)) (phaseOrthPart (levi₂ m)) * k := by
  obtain ⟨a₁, u₁, κ₁, h₁⟩ := exists_iwasawa_toUnits (levi₁ m)
  obtain ⟨a₂, u₂, κ₂, h₂⟩ := exists_iwasawa_toUnits (levi₂ m)
  have hm : (blockShape r t).leviEmbedding ℂ m =
      GeneralLinear.Iwasawa.diagonalUnits (join a₁ a₂) *
        (blockShape r t).leviEmbedding ℂ (leviOf u₁.val u₂.val) *
          Unitary.toUnits (diagU κ₁ κ₂) := by
    rw [diagonalUnits_join, toUnits_diagU, ← map_mul, ← map_mul, ← leviOf_mul,
      ← leviOf_mul, ← h₁, ← h₂, leviOf_levi]
  have hv := leviOf_mem_upperUnipotent u₁.2 u₂.2
  have h₃ : phaseOrthPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k) =
      phaseMatrix (join a₁ a₂) * (diagU κ₁ κ₂ * k) := by
    rw [hm, mul_assoc, ← map_mul]
    exact phaseOrthPart_iwasawa_toUnits (join a₁ a₂) ⟨_, hv⟩ (diagU κ₁ κ₂ * k)
  rw [h₃, phaseMatrix_join, ← mul_assoc, ← diagU_mul, h₁, h₂, phaseOrthPart_iwasawa_toUnits,
    phaseOrthPart_iwasawa_toUnits]

/-! ### The upper triangular factor and its Levi part -/

/-- The upper triangular Iwasawa factor `b(g) = g κ̂(g)⁻¹`. -/
def borelPart (g : Langlands.GeneralLinear (r + t + 2) ℂ) : Langlands.GeneralLinear (r + t + 2) ℂ :=
  g * (Unitary.toUnits (phaseOrthPart g))⁻¹

theorem borelPart_mul (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    borelPart g * Unitary.toUnits (phaseOrthPart g) = g := by
  rw [borelPart, inv_mul_cancel_right]

theorem borelPart_iwasawa (a : Fin (r + t + 2) → ℂˣ) (u : Langlands.GeneralLinear.upperUnipotent (r + t + 2) ℂ)
    {k : Langlands.GeneralLinear (r + t + 2) ℂ} (hk : k ∈ unitaryCompact ℂ (r + t + 2)) :
    borelPart (GeneralLinear.Iwasawa.diagonalUnits a * u.val * k) =
      GeneralLinear.Iwasawa.diagonalUnits a * u.val * (Unitary.toUnits (phaseMatrix a))⁻¹ := by
  rw [borelPart, phaseOrthPart_iwasawa a u hk, map_mul, _root_.mul_inv_rev]
  have : Unitary.toUnits (⟨k.val, hk⟩ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) = k := Units.ext rfl
  rw [this, ← mul_assoc, mul_inv_cancel_right]

theorem borelPart_isUpperTriangular (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    ((borelPart g : Langlands.GeneralLinear (r + t + 2) ℂ) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ).IsUpperTriangular := by
  obtain ⟨a, u, k, hk, rfl⟩ :=
    Langlands.Archimedean.ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  rw [borelPart_iwasawa a u hk]
  have hinv : (((Unitary.toUnits (phaseMatrix a))⁻¹ : Langlands.GeneralLinear (r + t + 2) ℂ) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) =
      star ((phaseMatrix a : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) := rfl
  change ((Matrix.diagonal (fun l => (a l : ℂ)) *
    ((u : Langlands.GeneralLinear (r + t + 2) ℂ) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)) *
      (((Unitary.toUnits (phaseMatrix a))⁻¹ : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)).IsUpperTriangular
  rw [hinv, phaseMatrix_val, star_eq_conjTranspose, diagonal_conjTranspose]
  exact (isUpperTriangular_diagonal_mul a u).mul (Matrix.blockTriangular_diagonal _)

theorem borelPart_mem_parabolic (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    borelPart g ∈ (blockShape r t).parabolic ℂ :=
  mem_parabolic_of_isUpperTriangular (borelPart_isUpperTriangular g)

/-- The Levi part `m(g)` of the upper triangular factor `b(g)`. -/
def leviPart (g : Langlands.GeneralLinear (r + t + 2) ℂ) : (blockShape r t).Levi ℂ :=
  (blockShape r t).leviProjection ℂ ⟨borelPart g, borelPart_mem_parabolic g⟩

theorem borelPart_mul_unitary (g : Langlands.GeneralLinear (r + t + 2) ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    borelPart (g * Unitary.toUnits k) = borelPart g := by
  rw [borelPart, borelPart, phaseOrthPart_mul_unitary, map_mul, _root_.mul_inv_rev, ← mul_assoc,
    mul_inv_cancel_right]

theorem leviPart_mul_unitary (g : Langlands.GeneralLinear (r + t + 2) ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    leviPart (g * Unitary.toUnits k) = leviPart g := by
  unfold leviPart
  congr 2
  exact borelPart_mul_unitary g k

theorem leviPart_unipotent_mul {v : Langlands.GeneralLinear (r + t + 2) ℂ}
    (hv : v ∈ (blockShape r t).unipotentSubgroup ℂ) (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    leviPart (v * g) = leviPart g := by
  obtain ⟨w, hw, hwv⟩ := hv
  have hb : borelPart (v * g) = v * borelPart g := by
    rw [borelPart, borelPart, phaseOrthPart_upper_mul
      (mem_upperUnipotent_of_mem_unipotentSubgroup ⟨w, hw, hwv⟩), mul_assoc]
  have hp : (⟨borelPart (v * g), borelPart_mem_parabolic _⟩ : (blockShape r t).parabolic ℂ) =
      w * ⟨borelPart g, borelPart_mem_parabolic g⟩ := by
    apply Subtype.ext
    change borelPart (v * g) = w.val * borelPart g
    rw [hb, ← hwv]
    rfl
  unfold leviPart
  rw [hp, map_mul]
  have hw1 : (blockShape r t).leviProjection ℂ w = 1 := hw
  rw [hw1, one_mul]

theorem leviPart_leviEmbedding_mul (m : (blockShape r t).Levi ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    leviPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k) =
      leviOf (levi₁ m * (Unitary.toUnits (phaseOrthPart (levi₁ m)))⁻¹)
        (levi₂ m * (Unitary.toUnits (phaseOrthPart (levi₂ m)))⁻¹) := by
  have hb : borelPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k) =
      (blockShape r t).leviEmbedding ℂ (leviOf (levi₁ m * (Unitary.toUnits (phaseOrthPart (levi₁ m)))⁻¹)
        (levi₂ m * (Unitary.toUnits (phaseOrthPart (levi₂ m)))⁻¹)) := by
    rw [borelPart, phaseOrthPart_leviEmbedding_mul, map_mul, _root_.mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right, toUnits_diagU, ← map_inv, ← map_mul]
    congr 1
    conv_lhs => rw [← leviOf_levi m]
    rw [leviOf_inv, ← leviOf_mul]
    rfl
  unfold leviPart
  have hp : (⟨borelPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k),
      borelPart_mem_parabolic _⟩ : (blockShape r t).parabolic ℂ) =
      (blockShape r t).leviInParabolic ℂ (leviOf (levi₁ m * (Unitary.toUnits (phaseOrthPart (levi₁ m)))⁻¹)
        (levi₂ m * (Unitary.toUnits (phaseOrthPart (levi₂ m)))⁻¹)) :=
    Subtype.ext hb
  rw [hp, GeneralLinear.BlockShape.leviProjection_section]

/-- The determinant of a unitary matrix has norm one. -/
theorem norm_det_toUnits {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖((Unitary.toUnits k : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 :=
  norm_det_eq_one_of_star_mul (Matrix.mem_unitaryGroup_iff'.mp k.2)

/-- Right multiplication of the blocks by unitary elements preserves the modulus. -/
theorem leviModulus_mul_unitary (m : (blockShape r t).Levi ℂ)
    (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    leviModulus ℂ r t (leviOf (levi₁ m * Unitary.toUnits x) (levi₂ m * Unitary.toUnits y)) =
      leviModulus ℂ r t m := by
  unfold leviModulus normalizedAbs
  change (‖((levi₁ m * Unitary.toUnits x : Langlands.GeneralLinear (r + 1) ℂ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ ^ Module.finrank ℝ ℂ) ^ (t + 1) /
    (‖((levi₂ m * Unitary.toUnits y : Langlands.GeneralLinear (t + 1) ℂ) :
      Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ ^ Module.finrank ℝ ℂ) ^ (r + 1) =
    (‖((levi₁ m : Langlands.GeneralLinear (r + 1) ℂ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ ^ Module.finrank ℝ ℂ) ^ (t + 1) /
    (‖((levi₂ m : Langlands.GeneralLinear (t + 1) ℂ) :
      Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ ^ Module.finrank ℝ ℂ) ^ (r + 1)
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, norm_det_toUnits,
    norm_det_toUnits, mul_one, mul_one]

theorem leviModulus_leviPart_leviEmbedding_mul (m : (blockShape r t).Levi ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    leviModulus ℂ r t (leviPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k)) =
      leviModulus ℂ r t m := by
  rw [leviPart_leviEmbedding_mul, ← map_inv, ← map_inv, leviModulus_mul_unitary]

/-- Shahidi's height is computed by the Levi part `m(g)`. -/
theorem heightPower_eq_leviPart (s : ℂ) (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    heightPower ℂ r t s g = Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
      (Real.log (leviModulus ℂ r t (leviPart g)) : ℂ)) := by
  conv_lhs => rw [← borelPart_mul g]
  exact heightPower_mul s ⟨borelPart g, borelPart_mem_parabolic g⟩ (phaseOrthPart g).2

/-- `b(g)` is the product of an element of the unipotent radical and the Levi part. -/
theorem exists_borelPart_eq (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    ∃ v ∈ (blockShape r t).unipotentSubgroup ℂ,
      borelPart g = v * (blockShape r t).leviEmbedding ℂ (leviPart g) := by
  let p : (blockShape r t).parabolic ℂ := ⟨borelPart g, borelPart_mem_parabolic g⟩
  refine ⟨((blockShape r t).unipotentPart ℂ p).val.val,
    ⟨((blockShape r t).unipotentPart ℂ p).val, ((blockShape r t).unipotentPart ℂ p).2, rfl⟩, ?_⟩
  have h := ((blockShape r t).decomposition ℂ).left_inv p
  change ((blockShape r t).unipotentPart ℂ p).val * (blockShape r t).leviInParabolic ℂ
    ((blockShape r t).leviProjection ℂ p) = p at h
  have h' := congrArg Subtype.val h
  rw [Subgroup.coe_mul, GeneralLinear.BlockShape.leviInParabolic_val] at h'
  exact h'.symm

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockLeviIwasawa
