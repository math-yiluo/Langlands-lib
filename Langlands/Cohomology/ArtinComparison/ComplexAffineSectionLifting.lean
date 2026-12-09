import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import Langlands.Cohomology.ArtinComparison.LocalCechExactness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-! # Lifting analytic sections over affine opens near the fibres of a morphism -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- Let `f : X ⟶ Y` be a morphism of complex schemes locally of finite type, with `X` reduced and
`Y` affine, let `U ⊆ X` be an affine open and `p : G ⟶ F` an epimorphism of coherent
`𝒪_X`-modules. Then, near every point `b` of `Yᵃⁿ`, analytic sections of `Fᵃⁿ` over
`U(ℂ) ∩ (fᵃⁿ)⁻¹(V)` lift along `pᵃⁿ`: for every open `V ⊆ Yᵃⁿ` containing `b` and every section
`s` of `Fᵃⁿ` over `U(ℂ) ∩ (fᵃⁿ)⁻¹(V)`, there is an open `b ∈ V' ⊆ V` such that the restriction of
`s` to `U(ℂ) ∩ (fᵃⁿ)⁻¹(V')` comes from a section of `Gᵃⁿ`. This is local surjectivity, for the
topology of `Yᵃⁿ`, of the morphism of presheaves `V ↦ Gᵃⁿ(U(ℂ) ∩ (fᵃⁿ)⁻¹(V)) ⟶
Fᵃⁿ(U(ℂ) ∩ (fᵃⁿ)⁻¹(V))`.

It follows from Cartan's Theorem B (H. Cartan, *Faisceaux analytiques sur les variétés de Stein*,
Séminaire Henri Cartan 1951–52, exposé 18, §4, Théorème B, and §5, Corollaire 2). Embed `U(ℂ)` as a
closed analytic subset of some `ℂᴹ` and `Yᵃⁿ` as one of some `ℂᴺ`, and let `V'` be the trace on
`Yᵃⁿ` of a small open ball around `b`. Through the graph of `fᵃⁿ`, the open `U(ℂ) ∩ (fᵃⁿ)⁻¹(V')`
is a closed analytic subset of the Stein manifold `ℂᴹ × ball`. The kernel of `pᵃⁿ` is the
analytification of the coherent kernel of `p` (Serre, *Géométrie algébrique et géométrie
analytique*, n° 9, Proposition 10), a coherent analytic sheaf; extended by zero it stays coherent on
`ℂᴹ × ball` (*loc. cit.* n° 3, Proposition 1). So its first cohomology over
`U(ℂ) ∩ (fᵃⁿ)⁻¹(V')` vanishes and `pᵃⁿ` is surjective on sections there. -/
def ComplexAffineSectionLiftingStatement : Prop :=
  ∀ (X Y : Over (Spec (.of ℂ))) [IsReduced X.left] [LocallyOfFiniteType X.hom] [IsAffine Y.left]
    [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) (U : X.left.Opens), IsAffineOpen U →
      ∀ {G F : X.left.Modules} (p : G ⟶ F), G.IsCoherent → F.IsCoherent → Epi p →
        Presheaf.IsLocallySurjective (Opens.grothendieckTopology (complexPoints Y))
          (Functor.whiskerLeft
            (interPreimage (complexPointMap f) (complexZariskiOpen X U)).op
            ((PresheafOfModules.toPresheaf _).map ((complexModuleAnalytification X).map p).val))

end Langlands.Cohomology.ArtinComparison
