# Uniform Lie transport after extension of constants

`CameralFrameMap.uniform_lieTransport` gives the conjugacy of a Lie
vector needed in the proof of Ngô, Proposition 3.5.1 via Lemma 3.5.4.
It takes a twisted Kostant pair over the disc with affine group, a
cameral Weyl action and a normalized root evaluation of the centralizer.
It assumes a finite ground field $k$, a finite extension $k_v/k$, a
reduced root datum with finite free lattices, and good characteristic
for both the split pinning and the cameral datum.

For a generically regular section $x$ the result gives $N>1$. For every
finite extension $k'/k$ let $c$ be the pullback of $x$ to the spectrum
of $k_v[[t]]\otimes_k k'$ and let $d$ agree with $c$ modulo $t^N$.
Then `DiscTransport` supplies $g$ reducing to $1$ and a tangent element
of the centralizer at $d$ mapping to $\operatorname{Ad}(g)\epsilon(c)$.
It also records that both parameters lie in the regular open everywhere
on the punctured extended disc.

Take the maximum of the orders from `CameralFrameMap.uniform` for
comparison of the cameral covers and `DiscOpen.uniform` for the regular
open. The former gives a frame map preserving the outer frame and
inducing the identity on tests over the special fibre. The latter
applies to both parameters, so their common regular locus contains the
dense punctured disc. The extended ring is reduced and complete for the
ideal of the special fibre. Surjectivity of the cameral cover follows
from `toralTwistCover`. These facts give the hypotheses for
`exists_lieTransport`, applied with the first power of the ideal so
that its reduction agrees with `discReduction` at level one.
