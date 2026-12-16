import Langlands.GroupScheme.ZExtension
import Langlands.GroupScheme.Torus.PointsTensorGalois

/-! # Z-extensions adapted to finite Galois fields -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois

universe u

/-- A splitting field and a basis of characters indexed by a disjoint union
of copies of the regular Galois set. -/
def HasRegularBasis (F E : Type u) [Field F] [Field E] [Algebra F E]
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) : Prop :=
  IsSplitTorus (baseChanged F E Z).toGrp ∧
    ∃ (I : Type u) (_ : Finite I)
      (b : Module.Basis ((E ≃ₐ[F] E) × I) ℤ (characterLattice (baseChanged F E Z))),
      ∀ (σ τ : E ≃ₐ[F] E) (i : I),
        characterLattice.galoisRepresentation F E Z σ (b (τ, i)) = b (σ * τ, i)

/-- One auxiliary torus suffices to specify how large a splitting field is
needed. The kernel can be adapted to every finite Galois field splitting it. -/
def RegularZExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G →
    ∃ S : CommGroupScheme (Spec (CommRingCat.of F)), IsTorus S.toGrp ∧
    ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E],
      IsSplitTorus (baseChanged F E S).toGrp → ∃ z : ZExtension G, HasRegularBasis F E z.Z

end Langlands.Endoscopy.LocalDuality
