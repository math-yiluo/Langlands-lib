import Langlands.Endoscopy.Real.ProductDeterminant
import Langlands.Endoscopy.Parameter.DirectSumL

/-! # Separating and recombining the two families of standard rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL _root_.Matrix

universe u
variable {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]

namespace Blocks

variable {I J : Type} [DecidableEq I] [DecidableEq J] {d : I → ℕ} {N : ℕ}

theorem restrict {R : Type*} [Zero R] (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
    (f : J → I) (hf : Function.Injective f) (x y : Σ j, Fin (d (f j))) :
    blockDiagonal' M ⟨f x.1, x.2⟩ ⟨f y.1, y.2⟩ =
      blockDiagonal' (fun j => M (f j)) x y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  by_cases hij : i = j
  · subst j; simp
  · exact (blockDiagonal'_apply_ne M a b (hf.ne hij)).trans
      (blockDiagonal'_apply_ne (fun j => M (f j)) a b hij).symm

/-- A local representation expressed in a fixed enumeration of the row coordinates. -/
def Assembled (ρ : ∀ i, LRep k W (d i)) (e : Fin N ≃ Σ i, Fin (d i))
    (σ : LRep k W N) : Prop :=
  ∀ t, (σ.val t).val = matrix e (fun i => ((ρ i).val t).val)

variable [Fintype I] {ρ : ∀ i, LRep k W (d i)} {e : Fin N ≃ Σ i, Fin (d i)}
  {σ : LRep k W N}

theorem exists_assembled (hs : DirectSumLStatement.{u}) (ρ : ∀ i, LRep k W (d i))
    (e : Fin N ≃ Σ i, Fin (d i)) : ∃ σ, Assembled ρ e σ := by
  let f := (Fintype.equivFin I).symm
  let g := Equiv.sigmaCongrLeft (β := fun i => Fin (d i)) f
  obtain ⟨σ,hσ⟩ := hs (n := fun j => d (f j)) (fun j => ρ (f j)) (g.trans e.symm)
  refine ⟨σ, fun t => ?_⟩
  rw [hσ]
  ext x y
  let M := fun i => ((ρ i).val t).val
  change blockDiagonal' (fun j => M (f j)) (g.symm (e x)) (g.symm (e y)) =
    blockDiagonal' M (e x) (e y)
  rw [← restrict M f f.injective]
  change blockDiagonal' M (g (g.symm (e x))) (g (g.symm (e y))) = _
  rw [g.apply_symm_apply, g.apply_symm_apply]

theorem Assembled.det (h : Assembled ρ e σ) (t : LSource k W) :
    GeneralLinearGroup.det (σ.val t) = ∏ i, GeneralLinearGroup.det ((ρ i).val t) := by
  apply Units.ext
  change (σ.val t).val.det = _
  rw [h t, matrix_det]
  exact (map_prod (Units.coeHom ℂ) (fun i => GeneralLinearGroup.det ((ρ i).val t)) Finset.univ).symm

theorem Assembled.parity (h : Assembled ρ e σ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hp : ∀ i, HasParity (.untwisted _) (ρ i).val ε) :
    HasParity (.untwisted _) σ.val ε :=
  Blocks.parity e _ (fun i => (ρ i).val) σ.val hε hp h

end Blocks

open CM Blocks

variable {s : Shape} {m n : ℕ}

/-- The row order places both partial sums on the diagonal, including the full
matrix entries inside every row. -/
theorem CM.rowOrder_blocks (r : Fin m ≃ SIndex s) (q : Fin n ≃ OIndex s)
    (M : ∀ i : s.I, Matrix (Fin (s.rank i)) (Fin (s.rank i)) ℂ) :
    (matrix (rowOrder r q) M).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (matrix r (fun i => M i.1)) 0 0 (matrix q (fun i => M i.1)) := by
  have he (j : Fin m ⊕ Fin n) : rowOrder r q (finSumFinEquiv j) =
      joinIndex s ((Equiv.sumCongr r q) j) :=
    congrArg ((Equiv.sumCongr r q).trans (joinIndex s)) (finSumFinEquiv.symm_apply_apply j)
  ext x y
  change blockDiagonal' M (rowOrder r q (finSumFinEquiv x)) (rowOrder r q (finSumFinEquiv y)) = _
  rw [he, he]
  cases x with
  | inl x =>
    cases y with
    | inl y => exact Blocks.restrict M (fun i : Symplectic s => i.1) Subtype.val_injective (r x) (r y)
    | inr y =>
      have hn : (r x).1.1 ≠ (q y).1.1 := fun h => (q y).1.2 (h ▸ (r x).1.2)
      exact blockDiagonal'_apply_ne M (r x).2 (q y).2 hn
  | inr x =>
    cases y with
    | inl y =>
      have hn : (q x).1.1 ≠ (r y).1.1 := fun h => (q x).1.2 (h.symm ▸ (r y).1.2)
      exact blockDiagonal'_apply_ne M (q x).2 (r y).2 hn
    | inr y => exact Blocks.restrict M (fun i : OrthogonalSide s => i.1) Subtype.val_injective (q x) (q y)

theorem presents_of_assembled (ρ : ∀ i : s.I, LRep k W (s.rank i))
    {α : LRep k W m} {β : LRep k W n} {r : Fin m ≃ SIndex s} {q : Fin n ≃ OIndex s}
    (ha : Assembled (fun i : Symplectic s => ρ i.1) r α) (hb : Assembled (fun i : OrthogonalSide s => ρ i.1) q β) :
    Presents s (assemble (s := s) (C := LocalLabel k W) (fun i => lClassOf (ρ i))) α β 1 := by
  refine ⟨ρ, rowOrder r q, rfl, fun t => ?_⟩
  have H := standardMap_blocks (1 : LSource k W →* ℂˣ) (α.val t) (β.val t) t
  rw [MonoidHom.one_apply, map_one, one_mul, ha t, hb t, ← rowOrder_blocks r q
    (fun i => ((ρ i).val t).val)] at H
  ext x y
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  exact congrArg (fun M => M x y) H

end Langlands.Endoscopy.Real.ProductGlobalization
