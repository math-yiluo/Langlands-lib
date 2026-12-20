import Langlands.Endoscopy.Parameter.BlockGamma

/-! # The infinitesimal parameter of a block-diagonal L-parameter

Restricting an L-parameter to the Weil group through the diagonal of the Artin
norm, `w ↦ φ(w, diag(|w|^(1/2), |w|^(-1/2)))`, turns a block `τ |·|^(c/2) ⊠ S_d`
into the sum of the `d` blocks `τ |·|^((c + d - 1 - 2k)/2)`, `k < d`, of Deligne
length one. So two L-parameters with the same such expansion have conjugate
infinitesimal parameters `artinLambda`, which is the hypothesis of
`normalizedGamma_div`.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.LocalFactor.WeilDeligne

universe u v

/-- The exponents of the expansion of the block `τ |·|^(c/2) ⊠ S_d` into blocks of
Deligne length one: the `k`-th block, `k < d`, is `τ |·|^((c + d - 1 - 2k)/2)`. -/
def expandedExponent (c : ℤ) (d k : ℕ) : ℤ :=
  c + (d : ℤ) - 1 - 2 * (k : ℤ)

/-- Let `φ` be conjugate to the block-diagonal sum of the blocks
`τ i |·|^(c i / 2) ⊠ S_(d i)` and let `φ'` be conjugate to the block-diagonal sum,
in any order `σ`, of the blocks `τ i |·|^(expandedExponent (c i) (d i) k / 2) ⊠ S_1`,
`k < d i`. Then the infinitesimal parameters `artinLambda` of `φ` and `φ'` are
conjugate by one invertible matrix at every element of the Weil group. -/
def BlockLambdaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N r R : ℕ}
    (φ φ' : LRep nonarchimedean (weilSubgroup F E) N) {h : Fin r → ℕ}
    (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i)) (c : Fin r → ℤ)
    (d : Fin r → ℕ+) (e : (Σ i, Fin (h i) × Fin (d i)) ≃ Fin N) (g : ComplexGL N)
    (σ : Fin R ≃ Σ i, Fin (d i))
    (e' : (Σ k : Fin R, Fin (h (σ k).1) × Fin (1 : ℕ+)) ≃ Fin N) (g' : ComplexGL N),
    (∀ t : weilSubgroup F E × SL₂, (g : Matrix (Fin N) (Fin N) ℂ) * (φ.val t).val =
      Matrix.reindex e e (blockFamily F E τ c d t) * (g : Matrix (Fin N) (Fin N) ℂ)) →
    (∀ t : weilSubgroup F E × SL₂, (g' : Matrix (Fin N) (Fin N) ℂ) * (φ'.val t).val =
      Matrix.reindex e' e'
        (blockFamily F E (fun k => τ (σ k).1)
          (fun k => expandedExponent (c (σ k).1) (d (σ k).1) (σ k).2)
          (fun _ => 1) t) * (g' : Matrix (Fin N) (Fin N) ℂ)) →
    ∃ G : ComplexGL N, ∀ w : weilSubgroup F E,
      G * artinLambda F E φ w = artinLambda F E φ' w * G

end Langlands.Endoscopy.Parameter
