# Split centres of division similitude and unitary groups

Module `Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre`.

The inverse right-regular representation of a division algebra has a
nonzero weight element for every split torus mapping to its unit group.
For a torus point with unit \(g\), this element \(y\) satisfies
\(y g^{-1} = c y\) for the corresponding scalar character value \(c\).
Since \(y\) is invertible, its image in every coefficient algebra is
invertible. Cancellation gives \(g^{-1}=c\). In the similitude group the
unit coordinate determines the multiplier, so the torus points factor
through the scalar group with square multiplier.

The proof of `exists_factor_scalarTorus` uses the affine-point
comparison for the morphism forgetting the multiplier. It then uses
the rational-point factorization criterion for split tori over
infinite fields and the closed scalar inclusion to construct the
group-scheme factor. Any split torus containing the scalar torus also
factors through it. Cancelling the two closed inclusions gives
mutually inverse maps, proving `scalarTorus_isSplitComponent`.

For the unitary subgroup the multiplier is one. The scalar character
of a split torus in it therefore has square one. The split-torus
character lattice is torsion-free, so the scalar character and the
torus map are trivial. A trivial map is a closed immersion only for
the split torus of rank zero. This proves
`unitaryGroupScheme_isAnisotropic`.

Over \(\mathbb Q\) these two results give the split centres used by
Clozel in the compactness argument for the intermediate subgroup
(1991, Lemma 5.7).
