import Langlands.Shimura.LevelHecke
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Basic.Complex.Basic

/-! # Number field models from rational Hecke structures: statement -/

set_option autoImplicit false

open scoped TensorProduct

universe uG uV uK uM

namespace Langlands.Shimura.LevelHecke

/-- **Number field models from rational Hecke structures.** Let `G` be a topological group, `U`
a compact open subgroup and `π` an irreducible smooth complex representation of `G` on `V` whose
space `V^U` of `U`-fixed vectors is nonzero. Let `K₀ ⊆ ℂ` be a number field and `M` a
finite-dimensional `K₀`-vector space with `K₀`-linear operators `T g` (`g ∈ G`), and suppose
that `V^U` embeds `ℂ`-linearly into `ℂ ⊗_{K₀} M` so that the double coset operator `[U g U]`
on `V^U` corresponds to `1 ⊗ T g`. Then `π` is defined over a number field: there are a number
field `K`, an embedding `K₀ → K` and an embedding `j : K → ℂ` restricting to the given embedding
of `K₀`, and a representation `π_K` of `G` on a `K`-vector space `W` with an isomorphism
`ℂ ⊗_K W ≅ V` (scalars extended along `j`) intertwining `1 ⊗ π_K` with `π`. -/
def NumberFieldModelOfHeckeEmbeddingStatement : Prop :=
  ∀ {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : CompactOpenLevel G) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V), IsSmooth π → π.IsIrreducible →
    fixedVectors π U.subgroup ≠ ⊥ →
  ∀ {K₀ : Type uK} [Field K₀] [NumberField K₀] [Algebra K₀ ℂ]
    {M : Type uM} [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    (T : G → Module.End K₀ M) (ι : fixedVectors π U.subgroup →ₗ[ℂ] ℂ ⊗[K₀] M),
    Function.Injective ι →
    (∀ (g : G) (v : fixedVectors π U.subgroup),
      ι (heckeOperator π U U g v) = (T g).baseChange ℂ (ι v)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι' : K₀ →+* K) (j : K →+* ℂ),
      j.comp ι' = algebraMap K₀ ℂ ∧
      ∃ (W : Type uV) (_ : AddCommGroup W) (_ : Module K W) (πK : Representation K G W),
        letI : Algebra K ℂ := j.toAlgebra
        ∃ e : ℂ ⊗[K] W ≃ₗ[ℂ] V,
          ∀ h : G, e.toLinearMap ∘ₗ (πK h).baseChange ℂ = π h ∘ₗ e.toLinearMap

end Langlands.Shimura.LevelHecke
