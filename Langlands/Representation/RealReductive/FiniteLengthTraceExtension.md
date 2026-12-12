# Equality of traces from irreducible to finite-length Harish-Chandra modules

Module `Langlands.Representation.RealReductive.FiniteLengthTraceExtension`.

## Statement

Let `G` be a real reductive group of the linear class (`R : RealReductiveGroup 𝔸 G`), with
maximal compact subgroup `K = R.maximalCompact`. For a subgroup `H` of `G` with a measure `μ`
and a function `f : G → ℂ`, `HasTraceOn π H μ f c` says that the operator
`π(f) = ∫_H f(h) π(h) dμ(h)` (defined vectorwise) exists, is trace class and has trace `c`.

**Theorem** (`hasTraceOn_of_hasFiniteLength`). Let `(H₁, μ₁, f₁)` and `(H₂, μ₂, f₂)` be two such
data. Assume

1. `π(f₂)` has a trace on every Hilbert representation `π` of `G` admissible for `K`
   (`IsAdmissibleLC`), and
2. whenever the Harish-Chandra module `(ρ, dπ)` of such a `π` is irreducible
   (`GKModule.IsIrreducible`), every trace `c` of `π(f₁)` is also a trace of `π(f₂)`.

Then (2) holds for every admissible `π` whose Harish-Chandra module has finite length
(`GKModule.HasFiniteLength`).

**Corollary** (`hasTraceOn_top_of_hasFiniteLength`). Let `μ` be a Haar measure on `G`, `f` a
bi-`K`-finite test function (`f ∈ R.biKFiniteTestFunctions`) and `h : G → ℂ`. If every trace of
`π(h) = ∫_K h(k) π(k) dk` (`dk = R.maximalCompactHaar`) is the trace of `π(f) = ∫_G f(g) π(g) dμ(g)`
on every admissible `π` with irreducible Harish-Chandra module, then the same holds on every
admissible `π` whose Harish-Chandra module has finite length. Assumption (1) holds here since
`π(f)` has finite rank (`exists_hasTraceOn_of_mem_biKFiniteTestFunctions`).

This is the reduction to irreducible modules that the Euler–Poincaré function needs: the
Euler–Poincaré principle gives the trace of a density on `K` for every module of finite length,
and the Casimir multipliers compute traces only on modules with an infinitesimal character.

Auxiliary results:

- `HasTraceOn.eq_zero_of_subsingleton`: on the zero Hilbert space every trace is zero.
- `HasTraceOn.eq_zero_of_harishChandraSpace`: if the Harish-Chandra space of `V` is zero, then
  every trace on `V` is zero (the Harish-Chandra space is dense, `dense_harishChandraSpace`).
- `GKModule.isIrreducible_of_covBy_top`: the target of a surjective intertwiner of
  `(𝔤_ℂ, K)`-modules whose kernel is a maximal proper jointly stable subspace (covered by `⊤`
  in the lattice of jointly stable subspaces) is irreducible.
- `hasTraceOn_of_compositionSeries`: the induction on the length of a composition series.

## Proof

Fix a composition series `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ X_n = X` of the Harish-Chandra module `X` of `V`
(`gkCompositionSeries`, from the two chain conditions of finite length), and induct on `n`.

- `n = 0`: the Harish-Chandra space is zero, so `V = 0` and both traces are zero.
- `n + 1`: let `U = X_n`. The closure of `U` in `V` is a closed `G`-invariant subspace; the
  subrepresentation on it (`subRep`) has Harish-Chandra module isomorphic to `U`
  (`exists_intertwiner_subRep`), and the pulled-back series of length `n` ends at its whole
  Harish-Chandra module (`seriesComap`). The quotient representation (`quotientRep`) receives
  a surjective intertwiner from `X` with kernel `U` (`exists_intertwiner_quotientRep`); since `U`
  is covered by `X` in the lattice of stable subspaces, the quotient's Harish-Chandra module is
  irreducible (`GKModule.isIrreducible_of_covBy_top`).

  Traces add along the closed invariant subspace and its quotient, for any subgroup and
  function (`hasTraceOn_subquotient`). So the trace `c` of `π(f₁)` on `V` splits as `a + b` (on
  the subrepresentation and the quotient), and a trace `c'` of `π(f₂)` on `V`, which exists by (1),
  splits as `a' + b'`. By induction `a` is a trace of `π(f₂)` on the subrepresentation, and by (2)
  `b` is one on the quotient; traces are unique (`HasTraceOn.eq`), so `a' = a`, `b' = b`, and
  `c' = c`.

The corollary applies the theorem with `H₁ = K`, `μ₁ = dk`, `f₁ = h` and `H₂ = G`, `μ₂ = μ`,
`f₂ = f`.

## References

The reduction of trace identities to irreducible modules through composition series is standard;
compare the trace additivity in the Grothendieck group of Harish-Chandra modules
(`TraceAdditivityStatement`) and Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les
groupes de Lie réductifs II*, Ann. Sci. ÉNS 23 (1990).
