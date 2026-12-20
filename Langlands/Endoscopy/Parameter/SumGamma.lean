import Langlands.Endoscopy.Parameter.GammaCancellation

/-! # Normalized gamma factors of block-diagonal sums

Multiplicativity of the monodromy factor and of the normalized gamma factor of
`GammaCancellation` on direct sums of L-parameters, with the direct sum expressed by
conjugacy to a block-diagonal matrix (AGIKMS, Appendix A.1).
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u v

/-- Multiplicativity on block-diagonal sums: if `φ` is conjugate to the
block-diagonal sum of L-parameters `φs i`, then its monodromy factor and its
normalized gamma factor are the products of those of the summands, at every
argument. -/
def SumGammaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N r : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N) {n : Fin r → ℕ}
    (φs : ∀ i, LRep nonarchimedean (weilSubgroup F E) (n i))
    (e : (Σ i, Fin (n i)) ≃ Fin N) (g : ComplexGL N),
    (∀ t : weilSubgroup F E × SL₂, (g : Matrix (Fin N) (Fin N) ℂ) * (φ.val t).val =
      Matrix.reindex e e (Matrix.blockDiagonal' fun i => ((φs i).val t).val) *
        (g : Matrix (Fin N) (Fin N) ℂ)) →
    (∀ s : ℂ, monodromyFactor.{u,v} F E φ s = ∏ i, monodromyFactor.{u,v} F E (φs i) s) ∧
    ∀ (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) (s : ℂ),
      normalizedGamma.{u,v} F E φ ψ μ s = ∏ i, normalizedGamma.{u,v} F E (φs i) ψ μ s

end Langlands.Endoscopy.Parameter
