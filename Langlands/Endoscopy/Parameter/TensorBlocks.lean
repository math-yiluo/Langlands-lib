import Langlands.Endoscopy.Parameter.BlockGamma
import Langlands.Endoscopy.Parameter.WeilParity
import Langlands.Endoscopy.Parameter.Tensor

/-! # Block forms of associated L-parameters and of tensor products

An A-parameter conjugate to a block-diagonal sum of blocks `τ ⊠ S_a ⊠ S_b` has
associated L-parameter conjugate, by the same matrix, to the block-diagonal sum of
the blocks `τ |·|^((b-1-2j)/2) ⊠ S_a`, `0 ≤ j < b`, in the form used by
`BlockGammaStatement`. The tensor product of two L-parameters in that form, the
first with all Deligne lengths one, is again in that form.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure

universe u

/-- The block `τ ⊠ S_a ⊠ S_b` in the coordinates `(Fin h × Fin a) × Fin b`: the Weil
factor of `τ`, then the Library's matrix entries of `S_a` on the Deligne factor and of
`S_b` on the Arthur factor. -/
def arthurBlock {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {h : ℕ}
    (τ : LRep nonarchimedean (weilSubgroup F E) h) (a b : ℕ+)
    (t : ASource nonarchimedean (weilSubgroup F E))
    (x y : (Fin h × Fin a) × Fin b) : ℂ :=
  (τ.val (t.1.1, 1)).val x.1.1 y.1.1 * GlobalGL.arthurEntry a t.1.2 x.1.2 y.1.2 *
    GlobalGL.arthurEntry b t.2 x.2 y.2

/-- If an A-parameter is conjugate by `g` to the block-diagonal sum of the blocks
`τ i ⊠ S_(a i) ⊠ S_(b i)`, then its associated L-parameter is conjugate by the same `g`
to the block-diagonal sum, over the pairs `(i, j)` with `j < b i` (listed by any
enumeration `σ`), of the blocks `τ i |·|^((b i - 1 - 2j)/2) ⊠ S_(a i)`. -/
def ArthurBlocksStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N r : ℕ}
    (ψ : ARep nonarchimedean (weilSubgroup F E) N) {h : Fin r → ℕ}
    (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i)) (a b : Fin r → ℕ+)
    (e : (Σ i, (Fin (h i) × Fin (a i)) × Fin (b i)) ≃ Fin N) (g : ComplexGL N),
    (∀ t : ASource nonarchimedean (weilSubgroup F E),
      (g : Matrix (Fin N) (Fin N) ℂ) * (ψ.val t).val =
        Matrix.reindex e e (Matrix.blockDiagonal' fun i => arthurBlock (τ i) (a i) (b i) t) *
          (g : Matrix (Fin N) (Fin N) ℂ)) →
    ∀ {R : ℕ} (σ : Fin R ≃ Σ i, Fin (b i)),
    ∃ e' : (Σ k, Fin (h (σ k).1) × Fin (a (σ k).1)) ≃ Fin N,
      ∀ t : weilSubgroup F E × SL₂,
        (g : Matrix (Fin N) (Fin N) ℂ) * ((associatedArtinRep ψ).val t).val =
          Matrix.reindex e' e' (blockFamily F E (fun k => τ (σ k).1)
            (fun k => ((b (σ k).1 : ℕ) : ℤ) - 1 - 2 * ((σ k).2 : ℕ))
            (fun k => a (σ k).1) t) * (g : Matrix (Fin N) (Fin N) ℂ)

/-- If `φ` is conjugate to the block-diagonal sum of the blocks `τ₁ i |·|^(c₁ i / 2)`
(Deligne length one) and `χ` to that of the blocks `τ₂ j |·|^(c₂ j / 2) ⊠ S_(d₂ j)`,
then `φ ⊗ χ` is conjugate to the block-diagonal sum, over the pairs `(i, j)` (listed
by any enumeration `σ`), of the blocks `(τ₁ i ⊗ τ₂ j) |·|^((c₁ i + c₂ j)/2) ⊠ S_(d₂ j)`. -/
def TensorBlocksStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N₁ N₂ r₁ r₂ : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N₁)
    (χ : LRep nonarchimedean (weilSubgroup F E) N₂) {h₁ : Fin r₁ → ℕ} {h₂ : Fin r₂ → ℕ}
    (τ₁ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h₁ i))
    (τ₂ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h₂ j))
    (c₁ : Fin r₁ → ℤ) (c₂ : Fin r₂ → ℤ) (d₂ : Fin r₂ → ℕ+)
    (e₁ : (Σ i, Fin (h₁ i) × Fin ((1 : ℕ+) : ℕ)) ≃ Fin N₁)
    (e₂ : (Σ j, Fin (h₂ j) × Fin (d₂ j)) ≃ Fin N₂) (g₁ : ComplexGL N₁) (g₂ : ComplexGL N₂),
    (∀ t : weilSubgroup F E × SL₂, (g₁ : Matrix (Fin N₁) (Fin N₁) ℂ) * (φ.val t).val =
      Matrix.reindex e₁ e₁ (blockFamily F E τ₁ c₁ (fun _ => 1) t) *
        (g₁ : Matrix (Fin N₁) (Fin N₁) ℂ)) →
    (∀ t : weilSubgroup F E × SL₂, (g₂ : Matrix (Fin N₂) (Fin N₂) ℂ) * (χ.val t).val =
      Matrix.reindex e₂ e₂ (blockFamily F E τ₂ c₂ d₂ t) * (g₂ : Matrix (Fin N₂) (Fin N₂) ℂ)) →
    ∀ {R : ℕ} (σ : Fin R ≃ Fin r₁ × Fin r₂),
    ∃ (e : (Σ k, Fin (h₁ (σ k).1 * h₂ (σ k).2) × Fin (d₂ (σ k).2)) ≃ Fin (N₁ * N₂))
      (g : ComplexGL (N₁ * N₂)),
      ∀ t : weilSubgroup F E × SL₂,
        (g : Matrix (Fin (N₁ * N₂)) (Fin (N₁ * N₂)) ℂ) * ((tensorL φ χ).val t).val =
          Matrix.reindex e e (blockFamily F E (fun k => tensorL (τ₁ (σ k).1) (τ₂ (σ k).2))
            (fun k => c₁ (σ k).1 + c₂ (σ k).2) (fun k => d₂ (σ k).2) t) *
            (g : Matrix (Fin (N₁ * N₂)) (Fin (N₁ * N₂)) ℂ)

end Langlands.Endoscopy.Parameter
