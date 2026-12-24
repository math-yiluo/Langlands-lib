# The smaller stable forms in the geometric expansions

In *A stable trace formula I. General expansions*, §7, pp. 94–97,
Arthur uses the induction hypotheses on the proper auxiliary groups in
(7.5) and (7.6). `AuxiliaryResidualsStatement` specifies their role in
evaluating the two geometric expansions.

For a solution of `OrdinaryFamily` fix a setting and one of its ranges.
The orbital assertion uses a coherent family of Levi systems and levels
as in `OrdinaryLevelsStatement`. The elliptic assertion is on the
admissible submodule at a selected large set containing a finite place.
The local normalization, invariant expansions and transfer hypotheses
are those of `OrdinaryFamily.Inputs`.

* `StableBelow` asks for stability of the full residual on each immediate
  proper auxiliary group in this same range. These are the quasi-split
  groups of smaller derived dimension and, when applicable for a source
  that is not quasi-split, the quasi-split step at equal dimension.
* `IdentifiesBelow` asserts equality on the indicated test space between
  each smaller residual and the sum over the stable restriction used in
  the recursion. In the elliptic case the recursive coefficients also
  have the zero extension outside admissibility.

The statement makes these two assertions equivalent. Under smaller
stability it also gives `MatchedExpansion`. Every test in range admits
simultaneous matching tests of the same range. For every such choice
$g_e$ the endoscopic form is
\[
  \sum_e \iota(G,G'_e) S^{\widetilde G'_e}_k(g_e)
  + \epsilon(G) S^G_k(f),
\]
where the first sum uses the full smaller residuals and the last term
is included only for quasi-split $G$. Stability of the current residual
is nowhere imposed. The reverse implication in the equivalence concerns
separate identification on every smaller test space. Equality of just
the weighted sums is not asserted to imply smaller stability.
