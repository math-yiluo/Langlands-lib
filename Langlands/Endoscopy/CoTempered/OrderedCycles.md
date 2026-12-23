# From geometric cycle data to the ordered Levi comparison

`OrderedCyclesStatement` is a derived step in the use of the twisted Levi
normalization of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets* (arXiv:2410.13504v3,
§1.10, pp. 30–31 and the proof of Lemma 6.3.1 in §6.3, pp. 106–107).
It separates the geometric data of the cycles from the character identities
needed when applying the normalization.

## The product family

Let $\beta$ identify $H$ with a finite product of second countable local
groups $Y_j$ and carry the Haar measure to product measure. For each $j$
let $F_j$ be a finite weighted family of admissible irreducible classes.
`OrderedCycles.Realizes` requires a bijection from the occurrences of a
family $L$ on $H$ to tuples of occurrences of the $F_j$. The coefficient of
each occurrence is the product of the corresponding coefficients, and its
representation is equivalent to the external tensor of the indicated
models pulled back along $\beta$. The first assertion supplies such a
family and gives, for every such realization,
$$
 L_{\rm st}\left(\beta^*\bigotimes_j f_j\right)
   = \prod_j (F_j)_{\rm st}(f_j).
$$
Here the subscript denotes `OrderedNormalization.Family.stable`, the
weighted sum of ordinary characters. The formula includes the empty product.

## The original operators

In a local system with `PacketInput G`, fix a presentation at a key of
degree at most the degree of $G$, the common field data and the operators
attached to its table of transfers. `OrderedCycles.Data` keeps the unpaired
realizations, the standard sources, the factors of the original Levi
representation, the signed lifts and the residual charts. The residual
charts include the grid span and local solutions for matching.

For every signed Weyl element and every compatible choice of cycles,
`Row` supplies the source and target groups, orbit data and the individual
weighted families. The ordered products satisfy `OrderedSingle.Geometry`.
This includes geometric matching and the identifications of the ordinary or
principal representation on each block. The product group of the target
families is identified by a Haar preserving isomorphism. These data are
specified before choosing the descended operators on the GL quotients.

`Equation` assumes the unshifted trace normalization for each realization
of the product family. It uses multiplicative, measure preserving coordinates
that read the signed cycle positions and conjugate the lift to the cycle
action. The residual slices are rational tests. Their raw orbital integrals
must give GL test functions whose weighted orbit sums match with the stated
component ratio. The target test is supported on the identity components
of both residual factors and the source is unrestricted. The asserted trace
is `LeviIndex.pointTrace` for the original extension and the target is the
weighted sum of the three-factor characters in `Family.full`.

The second assertion constructs `OrderedNormalization.Data` with the same
Levi factors, ordered cuts, group automorphisms and standard sources. This
supplies the cycle transfers and product character formula for each descent.
The original trace normalization and the geometric comparisons are inputs.
