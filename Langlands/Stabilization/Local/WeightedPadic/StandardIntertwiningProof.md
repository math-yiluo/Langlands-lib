# Continuation of standard intertwining integrals on fixed spaces

`standardIntertwining` proves `StandardIntertwiningStatement`. The key
point is to obtain both a convergence region and generic injectivity
**on the parameter space of the twisted height**. Restricting a generic
result from a larger parameter space would require control of its
exceptional set along that restriction.

## One direction

Fix a pair of charts with the same Levi data, a height identification,
a tempered inducing representation and a full lattice. The proof of
`StandardChart.directional` first constructs the required quotient
measure. It then allows any such measure and any two full fixed blocks
at a common flat level.

1. `IntertwiningCoordinates` gives cocharacter presentations with the
   same centralizer. Enlarge the common compact subgroup to a compact
   open subgroup as in `IntertwiningHeight`. Both parabolics still have
   Iwasawa decompositions with this subgroup.
2. `IntertwiningContinuation` gives a continuous lift of the twisted
   parameters and a common open convergence region containing the lift
   of a whole translate of the imaginary torus. The construction uses
   `IntertwiningParameters`, `IntertwiningDecay` and `IntertwiningCone`.
   The same region works for the pulled-back inducing representation
   and for the irreducible summands used to test injectivity.
3. By `IntertwiningPicture`, restricting twisted fixed sections gives
   parameter-independent embeddings in the compact pictures. On the
   regular region the continued intertwiner preserves the level.
   `IntertwiningMeasure` compares the two normalizations of the quotient
   integral. `IntertwiningBlock` therefore gives an operator numerator
   on the blocks and the integral identity on the inverse image of the
   convergence region. This inverse image is open and contains the
   entire chosen translate.
4. Evaluations of lifted characters are height monomials. The scalar
   denominator thus has a finite Laurent expansion and is nonzero on
   that open set. The numerator has finite expansions on individual
   vectors. `expansion_operator` assembles these into one operator
   expansion by summing the rank-one maps given by the coordinates of a
   finite basis and the images of its vectors.
5. A lifted imaginary twist has unit norm at every group point.
   `IntertwiningBound` and `IntertwiningInjective` give injectivity of
   the compact numerator at every such twist where its denominator is
   nonzero. The block numerator inherits injectivity, and Laurent
   uniqueness makes this set of imaginary twists dense.

`finish_direction` now uses `IntertwiningFourier` to extend the cleared
identity from the chosen translate to every point where the block
integral exists. This accounts for the possibility that the block
integral converges on a larger set than the operator on all sections.

## Both directions and arbitrary fractions

`IntertwiningReduction` applies the directional result in both orders.
The two injectivity statements imply equality of the finite dimensions.
A common flat refinement exists by `IntertwiningHeight`. The Laurent
identities of `IntertwiningLaurent` yield cross multiplication for any
two continuing fractions and allow selection of a common projected
degree for numerator and denominator. Shifting that degree to zero
produces a relative fraction. Invertibility on a dense set transfers to
every continuing fraction, and the regular locus is open by continuity
there. For relative support, translation by a pulled-back ambient
parameter fixes each term, giving the two translation assertions.
