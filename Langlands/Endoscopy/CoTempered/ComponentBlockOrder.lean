import Langlands.Endoscopy.Parameter.BlockGamma
import Langlands.Endoscopy.Parameter.GammaProduct

/-! # Artin orders for the blocks in the scalar equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v

/-- Count the poles at one on the inertia-fixed monodromy kernel. For a
block presentation, the count uses the spectrum before twist and the
Deligne length of each block. -/
def ComponentBlockOrderStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N),
    let q := (residueCardinality F E : ℝ)
    artinOrder.{u,v} F E φ = -((weilSpectrum.{u,v} F E φ).count (q : ℂ) : ℤ) ∧
    ∀ {r : ℕ} {h : Fin r → ℕ} (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i))
      (c : Fin r → ℤ) (d : Fin r → ℕ+) (e : (Σ i, Fin (h i) × Fin (d i)) ≃ Fin N)
      (g : ComplexGL N),
      (∀ i (x : SL₂), (τ i).val (1, x) = 1) →
      (∀ t : weilSubgroup F E × SL₂, (g : Matrix (Fin N) (Fin N) ℂ) * (φ.val t).val =
        Matrix.reindex e e (blockFamily F E τ c d t) * (g : Matrix (Fin N) (Fin N) ℂ)) →
      artinOrder.{u,v} F E φ = -∑ i,
        ((weilSpectrum.{u,v} F E (τ i)).count
          ((Real.sqrt q : ℂ) ^ (c i + ((d i).val : ℤ) + 1)) : ℤ)

end Langlands.Endoscopy.CoTempered
