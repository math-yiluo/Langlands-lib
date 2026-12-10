# Semisimple modules with equal multiplicities

Module: `Langlands.Algebra.SemisimpleHomMultiplicity`, namespace
`Langlands.SemisimpleHomMultiplicity`.

This internal module proves two facts about modules over a `k`-algebra `A` (`k` a field).
Multiplicities are measured by `k`-dimensions of `Hom`-spaces from simple modules. Both
facts are standard consequences of the isotypic decomposition of a semisimple module. The
module builds them on Mathlib's isotypic components (`Mathlib.RingTheory.SimpleModule.Isotypic`).
The proof of `Langlands.RealReductive.KTypeMultiplicityStatement` applies them with
`A = ℂ[K]`, the group algebra of a compact group. For `(𝔤, K)`-modules, the decomposition
behind them is N. R. Wallach, *Real Reductive Groups I* (Academic Press, 1988), Lemma 3.3.3,
printed pp. 80–81: such a module is, as a `K`-module, the algebraic direct sum of its isotypic
components.

Throughout, `M`, `N`, `S`, `X`, `Y`, `Z` are `A`-modules that are also `k`-vector spaces with
`IsScalarTower k A _`, so every `Hom_A(S, M)` is a `k`-vector space.

## Main results

- `finrank_hom_eq_add S f g hf hg hfg`: let `0 → X → Y → Z → 0` be a short exact sequence of
  `A`-modules (`f` injective, `g` surjective, `range f = ker g`) with `Y` semisimple. If the
  three spaces `Hom_A(S, X)`, `Hom_A(S, Y)`, `Hom_A(S, Z)` are finite-dimensional over `k`, then
  `dim Hom_A(S, Y) = dim Hom_A(S, X) + dim Hom_A(S, Z)`. `S` is an arbitrary module here.
  Proof: rank–nullity for `F ↦ g ∘ F : Hom_A(S, Y) → Hom_A(S, Z)`. This map is surjective because
  maps into `Z` lift along the surjection `g` from the semisimple module `Y`
  (`IsSemisimpleModule.lifting_property`). Its kernel is the image of the injective map
  `F ↦ f ∘ F`, by exactness.
- `nonempty_linearEquiv hM hN hMN hNM : Nonempty (M ≃ₗ[A] N)`: let `M` and `N` be semisimple
  and assume every isotypic component of each is finitely generated. Assume also that for each
  simple submodule `m` of `M`, `Hom_A(m, M)` is finite-dimensional and has the same dimension
  as `Hom_A(m, N)`, and symmetrically for simple submodules of `N`. Then `M ≅ N` as `A`-modules.

## Proof of `nonempty_linearEquiv`

Choose a simple submodule `S_c` generating each isotypic component `c` of `M`. Let `Φ c` be the
isotypic component of type `S_c` in `N`.

- `Φ c` is an isotypic component of `N`. The dimension of `Hom_A(S_c, N)` equals that of
  `Hom_A(S_c, M)`, which is positive because it contains the inclusion (`finrank_hom_pos`).
  A nonzero map from the simple module `S_c` is injective, so its image is a simple submodule
  of `N` isomorphic to `S_c` (`exists_simple_linearEquiv_of_finrank_pos`).
- `Φ` is injective. If two types have the same component in `N`, a simple submodule of that
  component is isomorphic to both (`nonempty_linearEquiv_of_le_isotypicComponent`). So the two
  types are isomorphic and give the same component of `M`.
- `Φ` reaches every isotypic component of `N`, by the same argument with `M` and `N`
  exchanged, using `hNM`.
- `c ≅ Φ c` (`nonempty_isotypicComponent_linearEquiv`). A finitely generated isotypic module
  of type `S` is isomorphic to `S^n` for some `n` (`IsIsotypicOfType.linearEquiv_fun`). Every
  map from `S` lands in the isotypic component of type `S` (`homIsotypicEquiv`), and
  `Hom_A(S, S^n) ≅ Hom_A(S, S)^n` (`homCongrRight`, `homPiEquiv`). Hence
  `dim Hom_A(S, M) = n · dim End_A(S)` (`finrank_hom_of_linearEquiv_fun`), and the same holds
  for `N` with its exponent `n'`. Since `End_A(S)` is finite-dimensional
  (`finiteDimensional_end`) and nonzero (`finrank_end_pos`), equal dimensions give `n = n'`.

A semisimple module is the internal direct sum of its isotypic components
(`sSupIndep_isotypicComponents`, `sSup_isotypicComponents`). The family `Φ` is independent and
spans `N`, being a reindexing of all components of `N`. Assembling the isomorphisms `c ≅ Φ c`
over the direct sums gives `M ≅ N`.

## Other declarations

`range_le_isotypicComponent`, `homIsotypicEquiv`, `homCongrRight`, `homCongrLeft`
(precomposition with an isomorphism, `Hom_A(S, M) ≃ Hom_A(P, M)` for `S ≅ P`), and `homPiEquiv`
are the `k`-linear equivalences of `Hom`-spaces used above.
