# Uniform transport in outer frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemmas 3.5.2 and
3.5.4, pp. 43–45, uses an equivariant isomorphism of cameral covers which
induces the canonical identification on the special fibre. This module
applies `CameralApproximation.cameralApproximation` to produce the map on
frames used for pullback of centralizer sections.

`CameralFrameMap.ofAdic` takes an isomorphism from the cover of $d$ to the
cover of $c$ over a test scheme over the disc. Given an outer frame and a
lift, form the point of the first pullback, apply the isomorphism, and
read the Cartan coordinate of the result in the same frame. The first
projection identity makes this a lift of the second parameter. The
formula for `Frame.move_lift` and equivariance on the two pullbacks prove
compatibility with the semidirect product action. Projection to the
Cartan coordinate proves naturality and, on reduction, the identity of
frames.

For a generically regular integral parameter $x$, `uniform` uses requested
precision one. It yields a single $N>1$ for all finite extensions $k'/k$
of the constant field. Over the entire extended disc with ring
$k_v[[t]]\otimes_k k'$, take $c$ to be the pullback of $x$ and $d$ to
agree with $c$ modulo $t^N$. The parameters agree modulo $t$, and there
exists a map of frames from $d$ to $c$ preserving the outer frame. It is
the identity over any test on the special fibre where the two parameters
agree. This conclusion concerns the covers and their frames.
