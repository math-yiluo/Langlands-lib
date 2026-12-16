# Continuation in independent block determinant coordinates

For a parabolic attached to a cuspidal datum with $b$ blocks,
`datumBlockEquiv` identifies $\mathbb C^b$ with the full complex character
parameter space. Its forward map is `datumBlockParameter`, so a block receives
exactly its own determinant exponent. This also keeps the common central
direction, even when the initial plane lies in a centred subspace.

The construction derives surjectivity for any block shape. Restriction to
the block Levi is injective on rational characters by
`IsRationalLeviSubgroup.characterRestrict_bijective`. On that Levi,
`blockDetCombination_surjective` expresses the restriction as an integral
combination of block determinants. Each determinant is the restriction of
its parabolic counterpart by
`characterRestrict_blockLeviInclusion_parabolicBlockCharacter`. Lift this
combination back to the parabolic, extend scalars by tensor induction, and
transfer through `parameterRestrictIsoEquiv` for the standard family.
Linearity follows from the sum of pure tensors and injectivity for a datum
shape follows from `datumBlockParameter_injective`.

`DatumGramContour.HasBlockContinuation` asks for meromorphy in the independent
block variables on a domain containing $i\mathbb R^b$, a uniform bound along
$i\mathbb R^b$, and equality with the unweighted Levi coefficient on every
sufficiently regular singleton plane. `exists_blockContinuation` obtains
this for a cuspidal section with split-centre-trivial inducing realizations
and compact additive adelic quotient. Apply `exists_leviContinuation` and
use `datumBlockEquiv` as the coordinate system in its meromorphy assertion.
The imaginary points map to imaginary parameters by the pure tensor formula.
The initial values follow from `HasLeviContinuation.exists_initialPlane_eq`.
