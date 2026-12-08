# Normalized values of simultaneous segment reversal

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, printed p. 607,
define \(N=r^{-1}M\), with \(r\) a scalar product over inversions.
For simultaneous reversal of the segments in §I.8(ii), printed pp. 635–638,
these factors split into the corresponding products for the individual segments.

`segmentReversalNormalizedSlice_of_matchingParameters` takes unnormalized
presentations for the full and inner reversals with one common
\(\sigma\)-finite self-dual Haar measure. It takes a second family of
presentations related to the first by the cleared normalization equations.
The equations use one array of lists in the inner factors and the same
lists reindexed by fine block position in the full factors. Applications
use Langlands parameter witnesses to interpret the second family as
normalized intertwining operators. At a parameter where the second family
is regular and the full normalizing numerator is nonzero, the coarse
compact slice of the full value is the tensor of the inner values on the
input slice. The input slice lies in the span of products of inner
compact-finite vectors.

The proof combines the cleared unnormalized slice identity with the cleared
normalization equations. Tensoring the inner equations multiplies their scalar
factors. The full unnormalized denominator, the product of the inner
unnormalized denominators, and the normalizing numerator are nonzero on dense
sets of the independent inner parameters. Surjectivity of the affine map to
the fine parameters supplies a nonzero of the full unnormalized denominator.
Scalar evaluations of the cleared normalized equations are continuous,
allowing cancellation across the zeros of the auxiliary factors. The remaining
denominators are the normalized ones, which can be divided out at the given
parameter.
