# Holomorphic functions and open immersions

`IsComplexAnalyticAt.of_openImmersion_pullback` checks holomorphy of a
function on the complex points of a scheme by pulling it back along an
open immersion. The criterion applies at each complex point in the image.

The proof transports the finitely many local regular sections in a
holomorphic expression through the isomorphism onto the image of the
algebraic open. Regular-section evaluation commutes with the immersion.
On complex points the immersion is an open embedding, so its neighbourhood
filter maps onto the neighbourhood filter of the image point. This transfers
the germ of the holomorphic expression to the original function.
