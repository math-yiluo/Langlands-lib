# Parameter change and the stable part of a packet

The two statements in `Langlands.Endoscopy.Principal.SpectralPacket` are
derived from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix E.4–E.5, pp. 199–201. The character identity sums over the members
fixed by the pinned automorphism. The packet compatibility on p. 201 is a
substantive input to this reduction.

## Twisting parameters

Let $L$ have a projection to $W=W_F$ and a section $\iota$. In the
archimedean case take $L=W$. In the nonarchimedean case use
$L=W\times\mathrm{SL}_2(\mathbb C)$ with projection onto $W$.
Here $H,J$ denote the two **dual groups**. The relevant part of a tempered
endoscopic parameter $\psi:L\to H\rtimes W$ consists of continuity,
projection to $W$ and relatively compact first coordinate on $\iota(W)$.
Admissibility, including the required algebraicity on the Deligne factor,
and identification of the packets of the composites are external. The
calculation applies to continuous homomorphisms with the stated properties.
No simplicity or discreteness condition on the parameter is used.

`ParameterTwistStatement` uses the embedding ratio and coboundary of
`Langlands.Endoscopy.EmbeddingVariationStatement`. Put $p=\xi\circ\psi$,
$p'=\xi'\circ\psi$. For $s=\operatorname{pr}(x)$ the target gives
$$
 p'(x)=(\alpha(s),1)p(x),\qquad p(x)=(\alpha(s)^{-1},1)p'(x).
$$
In particular the extra Deligne factor is unchanged. Central multiplication
commutes with simultaneous conjugacy by $J$, in both directions. With
$g$ the Weil action on $J$ and subscripts $1$ denoting first coordinates,
the equivariance formula is
$$
 \theta_J(p'(x)_1)=z^{-1}\big(\alpha(s)\theta_J(p(x)_1)\big)g(s)(z).
$$
This is conjugation by $(z^{-1},1)$ in the semidirect product. The fixed
class suffices. Boundedness of $\alpha$ implies equivalence of boundedness
for $p$ and $p'$ by compactness of products and inversion. Temperedness of
$\psi$ alone imposes no such bound on the central variation. If using a
correspondence restricted to tempered parameters, both composites must
lie in its domain. The formulation also allows packet compatibility for a
particular pair outside that restriction.

## Reindexing

Take $G=G(F)$, $D=D(F)$ and $\chi=\chi_D\circ q$ from the same cocycle
via Artin reciprocity. `SpectralPacketStatement` uses continuity of $q$ and
$\chi_D$ and invariance of the inflation. Its packet function is evaluated
only on the given pair of representatives. For the application the function
must give the actual packets, independent of choice within a conjugacy class.
Index their union by separated irreducible Hilbert representatives. The
application must realize equivalence of the relevant smooth classes by bounded
equivalences with bounded inverses on these models. No unitarity of the
twisting character is used here.

`PacketTwistInput` requires that a member at $p$ goes to a member at $p'$
by tensoring with $\chi$ and that inverse twisting sends a member at $p'$
back to one at $p$. `IsScalarTwist` means there exists a continuous linear
equivalence $e$ with $\pi_j(g)e=\chi(g)e\pi_i(g)$. No packet bijection or
extension compatibility is part of the input. Separation and cancellation of
opposite twists yield the proposed mutually inverse bijections. Invariance
$\chi(\theta g)=\chi(g)$ preserves and reflects the pullback relation on
any two members. In particular the full bijection restricts to an equivalence
of the two `StableMembers` types, with the forward and inverse twists on
these types specified as well. These propositions state the reductions and
do not establish the packet compatibility or prove the general implications.
