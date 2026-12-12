# Limits of discrete series and imaginary induction

`ConnectedLimitInductionReductionStatement` states that the three propositions below imply `ConnectedNondegenerateLimitTemperedRealizationStatement` at the same universes. All groups here are connected linear real reductive groups. The module states the implications and inputs without proving them.

## Irreducibility of the translated module

`ConnectedNondegenerateLimitIrreducibleStatement` concerns a Hilbert representation δ satisfying `R.IsLimitOfDiscreteSeries 𝔥 lam Δ δ`. It asserts that if the parameter pairs nontrivially with every compact simple root of Δ, the canonical Harish-Chandra module of δ is irreducible. This includes nonvanishing. `GKModule.ofHilbertRepresentation` uses the smooth compact-finite vectors with the canonical compact and differentiated actions.

Knapp, Theorem 12.26(a),(b), printed p. 460, gives the irreducible character and the criterion for nonvanishing. The proof on pp. 461–462 uses multiplicity one to remove the possible multiplicity of the irreducible constituent in the translation. The module statement expresses the resulting simplicity of the translated representation up to infinitesimal equivalence. As in `LimitOfDiscreteSeries`, the regular parameter case includes the discrete series itself up to infinitesimal equivalence (p. 460). Remark (2) on p. 461 describes descent from the simply connected complexification case. The integrality conventions using λ + ρ and λ − ρ agree since 2ρ is a sum of roots.

## Coefficients in a given Hilbert model

`HasTemperedBifiniteCoefficients R π μ` tests functions
\(f(g)=\ell(\pi(g)x)\) with \(x\) compact-finite and \(\ell\) continuous and complex linear. It requires \(f|_{{}^0G}\in L^p(\mu)\) for every real \(p>2\) whenever the left and right compact translates of \(f\) span a finite-dimensional space (`IsKBifiniteFunction`). This predicate makes sense for a given measure. Its two applications here require a Borel Haar measure on \({}^0G\).

This is the coefficient test in Theorem 8.53(a), printed p. 260, in terms of the two compact actions of §VIII.4, printed p. 215. In a compact-invariant Hilbert norm the two compact-finite vectors give such a coefficient. For a nonzero vector in an irreducible representation, the span of its translates is dense. Consequently the map taking a functional to its coefficient at that vector is injective, so left compact finiteness of the function implies compact finiteness of the functional. This describes the same test after averaging the norm over the compact subgroup and avoids using the given inner product to identify a vector with a compact-finite functional.

`ConnectedIrreducibleLimitCoefficientsStatement` asserts this test for an irreducible limit. Its source is Theorem 12.26(a), especially the boundedness argument for **all** Cartan subgroups on printed p. 462, followed by Theorem 12.23(b) to (c), printed p. 456, and Theorem 8.53(a) and its Remarks. Irreducibility is assumed here, so no additional root condition is needed. The compact Cartan in the limit data gives \({}^0G=G\).

## Induction from discrete series

`ConnectedBifiniteDiscreteSeriesInductionStatement` concerns any irreducible admissible Hilbert representation satisfying the coefficient test, with `R.zeroGroup = ⊤`. It asks for a parabolic pair, an irreducible discrete series of its zero Levi, an imaginary parameter and a nonzero Harish-Chandra module morphism from the given module into the normalized induction's module. The discrete series has carrier universe `w` as does the original representation. Irreducible continuous Hilbert representations of second-countable groups are separable, so a countable Hilbert basis suffices for this choice. The induced space itself may live in a larger universe.

This is a consequence of Theorem 8.53(a) to (c), printed p. 260, in the compact-centre setting of §VIII.7, printed p. 226. An infinitesimal equivalence with a subrepresentation gives the morphism by inclusion. The formulation needs neither a prescribed parabolic nor a Hilbert isometry out of the given representation. In connected inner type the zero group removes the split central factor. The equality required here puts the whole group in the compact-centre setting.

The reduction follows Corollary 12.27, printed p. 461. The first input supplies simplicity, the second the coefficient condition and the third the ambient induction in which to realize the module unitarily.

## Source

A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (1986), `knapp-1986-representation-theory-semisimple-groups`, SHA-256 `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`. Printed pages are given above.
