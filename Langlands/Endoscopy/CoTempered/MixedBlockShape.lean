import Langlands.Endoscopy.CoTempered.MixedOperators
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.Parameter.TensorBlocks
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # The shape `φ₀ ⊠ S₂` of a mixed tensor block

An A-representation conjugate to the tensor block `τ ⊠ S_a ⊠ S₂`, where `τ` is trivial on
the Deligne `SL₂` and has a single irreducible Weil constituent, has the shape
`MixedOperators.Shape` of AGIKMS Proposition 4.5.2 with `φ₀ = τ ⊠ S_a`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil

universe u

/-- If `A` is conjugate to `arthurBlock τ a 2`, with `τ` trivial on the Deligne `SL₂` and
irreducible on the Weil group, then `A` has the shape `φ₀ ⊠ S₂` with `φ₀ = τ ⊠ S_a`. -/
def MixedBlockShapeStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {h : ℕ}
    (τ : LRep nonarchimedean (weilSubgroup F E) h) (b : IrreducibleBasis.{u,0} (weilSubgroup F E)),
    (∀ y : SL₂, τ.val (1, y) = 1) →
    matrixConstituents (wdWeil (artinNorm F E) τ) = {b} →
    ∀ (a : ℕ+) {n : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) n),
    SimConj (fun t => (A.val t).val) (arthurBlock τ a 2) →
    Nonempty (MixedOperators.Shape A)

end Langlands.Endoscopy.CoTempered
