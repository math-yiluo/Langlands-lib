# Number field models from rational Hecke structures: statement

This file states `Langlands.Shimura.LevelHecke.NumberFieldModelOfHeckeEmbeddingStatement` and
does not prove it.

## Setting

* `G` is a topological group (`IsTopologicalGroup`) and `U : CompactOpenLevel G` a compact open
  subgroup, with underlying subgroup `U.subgroup`.
* `π : Representation ℂ G V` is a complex representation on a vector space `V` that is smooth
  (`IsSmooth`: every vector has open stabilizer) and irreducible
  (`Representation.IsIrreducible`).
* `V^U = fixedVectors π U.subgroup` is the space of `U`-fixed vectors, assumed nonzero.
* For `g ∈ G`, `heckeOperator π U U g : V^U → V^U` is the double coset operator
  `[U g U] v = ∑_{k ∈ U / (U ∩ g U g⁻¹)} π(k g) v` (module `Langlands.Shimura.LevelHecke`).

## Statement

Let `K₀` be a number field with a ring embedding into `ℂ` (an `Algebra K₀ ℂ` instance), `M` a
finite-dimensional `K₀`-vector space and `T : G → End_{K₀}(M)` any family of `K₀`-linear
operators. Suppose `ι : V^U → ℂ ⊗_{K₀} M` is an injective `ℂ`-linear map with

  `ι([U g U] v) = (1 ⊗ T g)(ι v)`  for all `g ∈ G`, `v ∈ V^U`,

where `1 ⊗ T g` is `LinearMap.baseChange ℂ (T g)`. Then there exist

* a number field `K : Type`, a ring homomorphism `ι' : K₀ → K` and a ring homomorphism
  `j : K → ℂ` with `j ∘ ι' = (K₀ → ℂ)`;
* a `K`-vector space `W` (in the universe of `V`) and a representation `π_K` of `G` on `W`;
* a `ℂ`-linear isomorphism `e : ℂ ⊗_K W ≃ V`, where `ℂ` is a `K`-algebra through `j`,

such that `e ∘ (1 ⊗ π_K(h)) = π(h) ∘ e` for every `h ∈ G`. In words: if the Hecke module `V^U`
has a structure over `K₀` (it is cut out, compatibly with all double coset operators, inside the
scalar extension of a `K₀`-structure `M` with Hecke operators), then `π` itself is defined over
a finite extension of `K₀`.

No compatibility among the operators `T g` is assumed (they need not compose like double coset
operators), and `M` may be larger than `V^U`; only the image of `ι` carries the Hecke action.
The universes of `G`, `V`, `K₀` and `M` are independent level parameters `uG`, `uV`, `uK`, `uM`.

## Mathematical origin

This is the algebraic step of the standard argument that the finite part of a cohomological
automorphic representation is defined over a number field (as in Clozel, *Motifs et formes
automorphes*, §3): once the finite-level Hecke module `π_f^U` is known to have a rational
structure coming from the cohomology of a Shimura variety with coefficients in a local system
over `K₀`, the representation `π_f` has a model over a number field. The formulation here, with
an arbitrary topological group and an arbitrary embedding of `V^U` into a base-changed
`K₀`-space, isolates that step from the geometry.
