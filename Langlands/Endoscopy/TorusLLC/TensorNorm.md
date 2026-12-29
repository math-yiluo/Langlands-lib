# Tensoring a norm isomorphism

For a finite group \(G\) and an integral representation \(B\), suppose
the norm from coinvariants to invariants is bijective on restriction
to each subgroup. For every flat integral representation \(D\),
`tensorNormEquiv` identifies
\[
   (B\otimes D)_G \;\simeq\; (B\otimes D)^G
\]
by the sum of translates. In particular one can take \(D\) to be a
cocharacter lattice with a finite group action.

The proof uses the criterion for cohomological triviality in two
consecutive degrees. In degree \(-1\), injectivity of the norm implies
that each element killed by the norm belongs to the kernel of the
coinvariant projection. This kernel is the image of the first homology
boundary. In degree \(0\), surjectivity expresses every invariant as
a norm. Both Tate groups therefore vanish for each Sylow subgroup.
`Tate.pGroupTateVanishing` gives vanishing in every degree on each
Sylow subgroup. `Tate.FreeTensor.pGroup_tensor_isZero` preserves it
under the flat tensor factor, and `Tate.sylowTateVanishing` gives
vanishing for \(G\). The norm equivalence follows by applying
`Tate.coinvariantNormEquiv` in degrees \(-1\) and \(0\).
