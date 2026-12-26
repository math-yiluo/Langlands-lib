import Langlands.LocalFactor.CommonClosure
import Langlands.Endoscopy.Parameter.GlobalGL

/-! # Decomposition of an A-parameter into blocks `φ ⊠ S_b`

Every A-parameter of the Weil group of a `p`-adic field is conjugate to a block-diagonal
sum of blocks `φ ⊠ S_b`, where `φ` is an irreducible L-parameter with bounded image of the
Weil group and `S_b` is the `b`-dimensional irreducible algebraic representation of the
Arthur `SL₂` (AGIKMS, §1.5).
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure

universe u

/-- The block `φ ⊠ S_b` in the coordinates `Fin e × Fin b`: the L-parameter `φ` on the
Weil and Deligne factors, and the Library's matrix entries of `S_b` on the Arthur factor. -/
def temperedArthurBlock {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {e : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) e) (b : ℕ+)
    (t : ASource nonarchimedean (weilSubgroup F E)) (x y : Fin e × Fin b) : ℂ :=
  (φ.val t.1).val x.1 y.1 * GlobalGL.arthurEntry b t.2 x.2 y.2

/-- Every A-parameter `ψ` of rank `N` is conjugate, by one matrix `g` and one listing `σ`
of the coordinates, to the block-diagonal sum of finitely many blocks `φ i ⊠ S_(b i)`, where
each `φ i` is an L-parameter of positive rank with bounded image of the Weil group whose
only invariant subspaces are `0` and the whole space. -/
def ArthurDecompositionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N : ℕ}
    (ψ : ARep nonarchimedean (weilSubgroup F E) N),
    ∃ (r : ℕ) (e : Fin r → ℕ) (φ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (e i))
      (b : Fin r → ℕ+) (σ : (Σ i, Fin (e i) × Fin (b i)) ≃ Fin N) (g : ComplexGL N),
      (∀ i, 0 < e i) ∧ (∀ i, TemperedL (φ i)) ∧
      (∀ i (U : Submodule ℂ (Fin (e i) → ℂ)),
        (∀ z, ∀ v ∈ U, ((φ i).val z).val.mulVec v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ∀ t : ASource nonarchimedean (weilSubgroup F E),
        (g : Matrix (Fin N) (Fin N) ℂ) * (ψ.val t).val =
          Matrix.reindex σ σ (Matrix.blockDiagonal' fun i => temperedArthurBlock (φ i) (b i) t) *
            (g : Matrix (Fin N) (Fin N) ℂ)

end Langlands.Endoscopy.Parameter
