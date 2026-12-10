# Proof of `KTypeMultiplicityStatement`

Module: `Langlands.Representation.RealReductive.KTypeMultiplicityProof`.

`kTypeMultiplicity R : KTypeMultiplicityStatement R` proves the statement of
`Langlands.Representation.RealReductive.KTypeMultiplicityStatement` in full, for every
`R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact`. A type is a continuous homomorphism
`τ : K →* Matrix (Fin d) (Fin d) ℂ` whose representation on `ℂ^d` is irreducible. The
multiplicity `n_τ(X)` is the integer `dim_ℂ gkIntertwiners X.compactAction d τ`, the dimension
of the `K`-intertwiners from `ℂ^d` to `X`. The theorem proves:

1. for every type `τ`:
   - `gkIntertwiners X.compactAction d τ` is finite-dimensional for admissible `X`;
   - `n_τ(Y) = n_τ(X) + n_τ(Z)` for every short exact sequence `0 → X → Y → Z → 0` of
     admissible `(𝔤, K)`-modules (`GKModule.IsShortExact`);
   - some additive map `grothendieckGroup R →+ ℤ` sends the class of every finite-length
     Harish-Chandra module `X` to `n_τ(X)`;
2. two admissible modules with `n_τ(X) = n_τ(Y)` for every type `τ` have a `K`-equivariant
   complex-linear isomorphism between their carriers.

Sources: N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988. Lemma 3.3.3 (printed
pp. 80–81) says that a `(𝔤, K)`-module is, as a `K`-module, the algebraic direct sum of its
isotypic components; it rests on Lemmas 1.4.7–1.4.8 (printed p. 28). Lemma 3.3.4 (printed
p. 81) says that admissibility is equivalent to `dim Hom_K(W, V) < ∞` for every
finite-dimensional `K`-module `W`. The proof here recasts these facts as module theory over the
group algebra `ℂ[K]`: semisimplicity of `ρ.asModule` plays the role of Lemma 3.3.3, and the
finite-dimensionality of isotypic components under admissibility that of Lemma 3.3.4. The
additivity, the Grothendieck-group map and the isomorphism criterion are derived from these
facts below; they are not quoted from the book.

## Setting

`K` is compact: `R.isCompact_maximalCompact` (`Langlands.Representation.RealReductive.PolarFactors`).
For a `(𝔤, K)`-module `X`, the compatibility conditions `X.compatible` say that every vector is
`K`-finite and that every coefficient `k ↦ ℓ(ρ(k) v)` is continuous. Admissibility,
`IsAdmissibleGKModule`, says that `gkIntertwiners ρ d τ` is finite-dimensional for every
continuous `τ`. Under the first two conditions, `Langlands.KFiniteDual.isSemisimpleModule`
shows that `ρ.asModule` is a semisimple `ℂ[K]`-module.

## Declarations of this module

All of these sit in the namespace `Langlands.RealReductive.KTypeMultiplicity`, for a group `K`
and complex representations `ρ`, `σ` of `K`.

- `asModuleHom`: a `K`-equivariant linear map as a map of `ℂ[K]`-modules
  (`MonoidAlgebra.equivariantOfLinearOfComm`).
- `gkIntertwinersEquiv σ τ`: `gkIntertwiners σ d τ ≃ₗ[ℂ] Hom_{ℂ[K]}(ℂ^d, σ)`, where `ℂ^d` carries
  `Langlands.KFiniteDual.matrixRep τ`.
- `gkIntertwinersCongr e he τ`: transport of intertwiners along a `K`-equivariant linear
  isomorphism `e`.
- `simpleCarrierEquiv`, `finiteDimensional_ofSubmodule'`, `simpleCoordEquiv`,
  `isIrreducible_simpleCoord`. Let `m` be a simple `ℂ[K]`-submodule of `ρ.asModule`, where every
  vector of `ρ` is finite. Then `m` is finite-dimensional, since it lies in the orbit span of any
  nonzero vector (`Langlands.KFiniteDual.mem_orbitSpan_of_isSimpleModule`). In a chosen basis,
  `m` is isomorphic to `ℂ^d` with the representation `matrixRep (subMatrix m)` of its coordinate
  matrices (`Langlands.KFiniteDual.subMatrix`), and this matrix representation is irreducible.
- `simpleHomEquiv σ m`: `Hom_{ℂ[K]}(m, σ) ≃ₗ[ℂ] gkIntertwiners σ d (subMatrix m)`, obtained from
  `simpleCoordEquiv` and `gkIntertwinersEquiv`.
- `simpleHom_finrank`: let `ρ` be admissible with finite vectors and continuous coefficients, and
  let `ρ`, `σ` have the same multiplicities for all continuous irreducible matrix representations.
  Then for every simple submodule `m` of `ρ`, `Hom(m, ρ)` is finite-dimensional with the same
  dimension as `Hom(m, σ)`. The type `subMatrix m` is continuous
  (`Langlands.KFiniteDual.continuous_subMatrix`) and irreducible, so `simpleHomEquiv` reduces the
  claim to the hypothesis.
- `moduleFinite_isotypicComponent`: for compact `K` and admissible `ρ` with finite vectors and
  continuous coefficients, every isotypic component of `ρ.asModule` is finite-dimensional
  (`Langlands.KFiniteDual.finiteDimensional_block`), hence finitely generated over `ℂ[K]`.
- `exists_equiv_of_finrank_eq`: part 2 for representations of a compact group.
- `finrank_gkIntertwiners_add`: the additivity of part 1 for representations of a compact group.

## Proof of the statement

Finiteness is admissibility applied to the continuous homomorphism `τ`.

Additivity (`finrank_gkIntertwiners_add`). The maps `f`, `g` of a short exact sequence are
`K`-equivariant, so `asModuleHom` turns the sequence into a short exact sequence of
`ℂ[K]`-modules. Its middle term `Y` is semisimple. `gkIntertwinersEquiv` identifies each
`gkIntertwiners _ d τ` with `Hom_{ℂ[K]}(ℂ^d, _)`, and these spaces are finite-dimensional by
admissibility. Then `Langlands.SemisimpleHomMultiplicity.finrank_hom_eq_add` gives
`n_τ(Y) = n_τ(X) + n_τ(Z)`.

Grothendieck group. `n_τ` is invariant under equivalence of finite-length Harish-Chandra modules:
an equivalence is a `K`-equivariant linear isomorphism, and `gkIntertwinersCongr` preserves the
dimension. It therefore descends to a function `cls` on `HarishChandraIsoClass R`. Its
`ℤ`-linear extension `VirtualRepresentation.extend cls` to `HarishChandraIsoClass R →₀ ℤ` sends
each generator `[X]` to `n_τ(X)`. It vanishes on every relation `[Y] − [X] − [Z]` by
additivity, so it vanishes on `grothendieckRelations R`. The induced map on the quotient,
`Submodule.liftQ`, is the required additive map; its value at the class
`grothendieckGroup.ofObject R X` is `n_τ(X)`.

Part 2 (`exists_equiv_of_finrank_eq`). Both `ρ.asModule` and `σ.asModule` are semisimple
`ℂ[K]`-modules, and their isotypic components are finitely generated
(`moduleFinite_isotypicComponent`). By `simpleHom_finrank`, applied in both directions, every
simple submodule of either has `Hom`-spaces of the same finite dimension into both. So
`Langlands.SemisimpleHomMultiplicity.nonempty_linearEquiv` gives an isomorphism of
`ℂ[K]`-modules `ρ.asModule ≅ σ.asModule`. Its underlying complex-linear isomorphism of carriers
commutes with each `ρ(k)` and `σ(k)`, because these are the actions of the group elements
`single k 1 ∈ ℂ[K]`.

## Modules of the proof

- `Langlands.Algebra.SemisimpleHomMultiplicity`: additivity of `Hom`-dimensions along short
  exact sequences with semisimple middle term, and the isomorphism criterion for semisimple
  modules with equal multiplicities.
- `Langlands.Representation.KFiniteDual`: semisimplicity of representations of compact groups
  with finite vectors and continuous coefficients, finite-dimensionality of their isotypic
  components under admissibility, and the coordinate matrices of finite-dimensional
  subrepresentations.
- `Langlands.Representation.RealReductive.KTypeMultiplicityProof` (this module): the
  translation between intertwiners and `ℂ[K]`-module maps, and the statement.
