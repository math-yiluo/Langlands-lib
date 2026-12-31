import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.LocalGroupIso

/-! # Aligning a quasi-split inner identification with a rational isomorphism -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle

/-- The given local comparison of quasi-split groups agrees with an isomorphism
on the ground field up to a single source conjugation over each algebraically
closed overfield of the given finite Galois field. -/
def QuasiSplitInnerAlignmentStatement : Prop :=
  ∀ {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    {G H : GroupScheme (Spec (CommRingCat.of k))}, IsQuasiSplit G → IsQuasiSplit H →
    ∀ (φ : LocalGroupIso G H (cover k L)),
      (∀ σ : L ≃ₐ[k] L, ∃ g : cover k L ⟶ G.X,
        ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k L) (x : Z ⟶ G.X),
          φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow k L σ) x) →
      ∃ e : G ≅ H, ∀ (E : Type u) [Field E] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
        [IsAlgClosed E], ∃ g : cover k E ⟶ G.X,
        ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ G.X),
          x ≫ e.hom.hom.hom = φ.toFun (a ≫ coverMap k L E) ((a ≫ g) * x * (a ≫ g)⁻¹)

end Langlands.GroupScheme
