# Translation by an isolated lowest weight line

Fix a compact Cartan, a positive system, a starting parameter $s$ and a
weight $\eta$. For a compatible module $F$, `IsIsolatedBottomLine` requires
that its Cartan weight spaces span, its $\eta$ space has dimension one, and
no $\eta-\alpha$ occurs for a positive root $\alpha$. It also requires that
among the weights $\gamma$ of $F$, only $\eta$ gives the central character
of $s+\eta$ at $s+\gamma$.

`IsIsolatedBottomLine.exists_translation_factor` concerns a connected group,
a finite-dimensional $F$ and a module $X$ with the specified infinitesimal
character at $s$. It gives an irreducible Hilbert bottom factor of weight
$\eta$ whose translation of $X$ to the block at $s+\eta$ is equivalent to
translation by $F$. The carrier universes of the three modules agree.

The argument adapts `TranslationBottomSummand` to factors for which a
positive-root lower bound on every weight would be too strong.

* In `cyclic_spec`, a generator of the weight line is killed by every
  negative root space because the corresponding weight is absent. Its
  cyclic span is a joint submodule by connectedness. The cyclic weight
  theorem `compactCartanWeightSpaces_of_cyclic_lowestWeight` gives the
  positive-root lower bound inside this span. The multiplicity-one
  criterion `cyclicLieSubmodule_simple_of_weightLine` gives irreducibility.
* A stable complement exists by `exists_complexLieAlgebra_invariant_complement`
  and compact stability. Its weight spaces still span. By
  `exists_weight_of_tensorBlock`, a contribution to the specified block
  would require an occurring weight giving the target character. Only
  $\eta$ could do so, and its line is disjoint from the complement. This is
  the argument of `disjoint_block_eq_bot`.
* `translation_equivalent_of_compl_eq_bot` now discards the complement.
  The Hilbert realization of the cyclic summand comes from
  `exists_hilbertBottomFactor_of_irreducible`.
