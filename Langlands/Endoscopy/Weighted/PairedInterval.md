# Splitting coefficients along a paired Levi interval

This module applies the integral coroot calculation to the comparison in
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 17.18 (pp. 180–181), and specializes stable
splitting from Lemma 16.14 (p. 154) to the trivial induction.

`PairedInterval` assigns a pair of Levi subgroups to each element of an
ordered set with bottom and top. Both root sets increase, the bottom is
$M$ and the top has both full root systems. Each inclusion from $M$ has
matched permutation bases as in `PairedCoroots`. The bases can vary with
the inclusion.

`first` and `second` present the integral relations in the common rational
quotient by the second Levi relations. `corootImages` supplies the kernel
equalities needed by `CenterPresentation.ofRoots`. It also proves that the
two projected lattices at each $H$ are commensurable, with relative index
(second lattice first) equal to $c_H$, the ratio `pairedScalar` of the
fixed coroot indices at $H$ and $M$. At the top this is the coefficient
`CommonAction.coefficient`.

`complements_of_commensurable` transfers the lattice complement condition
from the first side to the second. The intersection on the second side
has finite index over its intersection with the first two lattices. The
latter group is zero, so torsion freeness makes the former zero too.
For the sum, adjoining first one and then the other first-side lattice to
the second-side sum gives two finite indices. Transitivity, using also the
ambient commensurability, proves the required finiteness.

With an isometric linear map matching the flats, `compare` now applies
`pairedSplitting` and the index calculation to obtain

$$ e_1(L,U,W)c_U c_W=c_L e_2(L,U,W). $$

The assumption about lattice complements is needed on the first side
only, and only for nonzero determinants. The formula also holds where
the determinant vanishes. `centers₁` and `centers₂` give the corresponding
centre conditions under the additional adapted basis hypotheses on the
induced systems.

In a trivial induction the identity translate contributes the full root
set in every cut. This proves `RootInduction.Cuts.admits_roots`.
`stable_splits` applies `StableRows.splitsOn` to these roots, with
ordinary splitting on all admitted systems and the specified centre
conditions. The result uses precisely the fixed-centre kernel $e$ of
the comparison above.
