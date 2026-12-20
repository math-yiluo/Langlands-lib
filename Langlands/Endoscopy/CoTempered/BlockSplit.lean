import Langlands.Endoscopy.CoTempered.StandardBlockSum
import Langlands.Endoscopy.Parameter.BlockDiagonal
import Langlands.Endoscopy.Parameter.BlockGamma

/-! # Splitting block presentations of L-parameters

An L-parameter whose values are simultaneously conjugate to block-diagonal matrices is a block
sum of two L-parameters (`IsBlockSum.exists_of_simConj`); in particular a presentation by a sum
of two multisets of blocks splits accordingly (`Presents.exists_isBlockSum`). Blocks
`ρ |·|^(c/2) ⊠ S_d` with conjugate Weil factors are conjugate (`blockEntry_simConj`).
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix
open scoped Kronecker

section LParameter
variable {k : LocalKind} {W : Type*} [Group W] [TopologicalSpace W] {N : ℕ}

/-- An L-parameter whose values are simultaneously conjugate to block sums is the block sum
of two L-parameters, conjugate to the two families of diagonal blocks. -/
theorem IsBlockSum.exists_of_simConj {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (φ : LRep k W N) {A₁ : LSource k W → Matrix m₁ m₁ ℂ}
    {A₂ : LSource k W → Matrix m₂ m₂ ℂ}
    (h : SimConj (fun x => (φ.val x : Matrix (Fin N) (Fin N) ℂ))
      (fun x => fromBlocks (A₁ x) 0 0 (A₂ x))) :
    ∃ (φ₁ : LRep k W (Fintype.card m₁)) (φ₂ : LRep k W (Fintype.card m₂)),
      IsBlockSum φ φ₁ φ₂ ∧
      SimConj (fun x => (φ₁.val x : Matrix (Fin (Fintype.card m₁)) (Fin (Fintype.card m₁)) ℂ))
        A₁ ∧
      SimConj (fun x => (φ₂.val x : Matrix (Fin (Fintype.card m₂)) (Fin (Fintype.card m₂)) ℂ))
        A₂ := by
  obtain ⟨e, P, hP⟩ := h
  set e₁ := (Fintype.equivFin m₁).symm
  set e₂ := (Fintype.equivFin m₂).symm
  set e' : Fin (Fintype.card m₁) ⊕ Fin (Fintype.card m₂) ≃ Fin N :=
    (Equiv.sumCongr e₁ e₂).trans e
  have hconj : ∀ x, ((P * φ.val x * P⁻¹ : ComplexGL N) : Matrix (Fin N) (Fin N) ℂ) =
      reindex e e (fromBlocks (A₁ x) 0 0 (A₂ x)) := by
    intro x
    have hx := hP x
    simp only at hx
    simp only [Units.val_mul]
    rw [hx, mul_assoc, Units.mul_inv, mul_one]
  have hread : ∀ x, blockRead e' P (φ.val x) =
      fromBlocks (reindex e₁.symm e₁.symm (A₁ x)) 0 0 (reindex e₂.symm e₂.symm (A₂ x)) := by
    intro x
    ext (i | i) (j | j) <;> simp [blockRead_apply, hconj, e', reindex_apply]
  obtain ⟨φ₁, φ₂, hs, h₁, h₂⟩ := IsBlockSum.of_blockDiagonal φ e' P
    (fun x => by rw [hread x, toBlocks_fromBlocks₁₂])
    (fun x => by rw [hread x, toBlocks_fromBlocks₂₁])
  refine ⟨φ₁, φ₂, hs, ⟨e₁.symm, 1, fun x => ?_⟩, ⟨e₂.symm, 1, fun x => ?_⟩⟩
  · dsimp only
    rw [Units.val_one, one_mul, mul_one, h₁ x, hread x, toBlocks_fromBlocks₁₁]
  · dsimp only
    rw [Units.val_one, one_mul, mul_one, h₂ x, hread x, toBlocks_fromBlocks₂₂]

/-- A presentation by a sum of two multisets splits the L-parameter as a block sum of two
L-parameters presented by the two multisets. -/
theorem Presents.exists_isBlockSum {L : Type*} [DecidableEq L] {κ : L → Type*}
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)] {B : ∀ l, LSource k W → Matrix (κ l) (κ l) ℂ}
    {φ : LRep k W N} {M₁ M₂ : Multiset L}
    (h : Presents κ B (fun x => (φ.val x : Matrix (Fin N) (Fin N) ℂ)) (M₁ + M₂)) :
    ∃ (N₁ N₂ : ℕ) (φ₁ : LRep k W N₁) (φ₂ : LRep k W N₂), IsBlockSum φ φ₁ φ₂ ∧
      Presents κ B (fun x => (φ₁.val x : Matrix (Fin N₁) (Fin N₁) ℂ)) M₁ ∧
      Presents κ B (fun x => (φ₂.val x : Matrix (Fin N₂) (Fin N₂) ℂ)) M₂ := by
  obtain ⟨r₁, v₁, h₁⟩ := Presents.exists_blockDiagonal (κ := κ) (B := B) M₁
  obtain ⟨r₂, v₂, h₂⟩ := Presents.exists_blockDiagonal (κ := κ) (B := B) M₂
  obtain ⟨φ₁, φ₂, hs, hc₁, hc₂⟩ := IsBlockSum.exists_of_simConj φ (h.blockSum h₁ h₂)
  exact ⟨_, _, φ₁, φ₂, hs, h₁.congr hc₁, h₂.congr hc₂⟩

end LParameter

section Blocks
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- A block is the Kronecker product of its twisted Weil factor and its Deligne factor. -/
theorem blockEntry_eq_kronecker {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (c : ℤ)
    (d : ℕ+) (t : weilSubgroup F E × SL₂) :
    blockEntry F E τ c d t =
      ((((artinNorm F E).half t.1 : ℂ) ^ c) • ((τ.val (t.1, 1) : ComplexGL h) :
        Matrix (Fin h) (Fin h) ℂ)) ⊗ₖ Matrix.of (GlobalGL.arthurEntry d t.2) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [blockEntry, kronecker_apply, Matrix.smul_apply, smul_eq_mul, of_apply]
  ring

/-- The values of an L-parameter on the Weil group, as matrices. -/
abbrev weilValues {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (w : weilSubgroup F E) :
    Matrix (Fin h) (Fin h) ℂ :=
  (τ.val (w, 1) : ComplexGL h)

/-- Blocks with conjugate Weil factors are conjugate. -/
theorem blockEntry_simConj {h h' : ℕ} {τ : LRep nonarchimedean (weilSubgroup F E) h}
    {τ' : LRep nonarchimedean (weilSubgroup F E) h'} (hτ : SimConj (weilValues τ) (weilValues τ'))
    (c : ℤ) (d : ℕ+) : SimConj (blockEntry F E τ c d) (blockEntry F E τ' c d) := by
  obtain ⟨e, P, hP⟩ := hτ
  let Q : (Matrix (Fin h × Fin d) (Fin h × Fin d) ℂ)ˣ :=
    { val := (P : Matrix (Fin h) (Fin h) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
      inv := ((P⁻¹ : (Matrix (Fin h) (Fin h) ℂ)ˣ) : Matrix (Fin h) (Fin h) ℂ) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)
      val_inv := by rw [← mul_kronecker_mul, Units.mul_inv, one_mul, one_kronecker_one]
      inv_val := by rw [← mul_kronecker_mul, Units.inv_mul, one_mul, one_kronecker_one] }
  refine ⟨Equiv.prodCongr e (Equiv.refl _), Q, fun t => ?_⟩
  have hre : ∀ (A : Matrix (Fin h') (Fin h') ℂ) (D : Matrix (Fin d) (Fin d) ℂ),
      reindex (Equiv.prodCongr e (Equiv.refl _)) (Equiv.prodCongr e (Equiv.refl _)) (A ⊗ₖ D) =
        reindex e e A ⊗ₖ D := by
    intro A D
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [reindex_apply]
  rw [blockEntry_eq_kronecker, blockEntry_eq_kronecker, hre]
  change (P : Matrix (Fin h) (Fin h) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) * _ =
    _ * (P : Matrix (Fin h) (Fin h) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, mul_smul_comm, hP t.1,
    ← smul_mul_assoc]
  congr 2

end Blocks

end Langlands.Endoscopy.Parameter
