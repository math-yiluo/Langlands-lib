# Conjugacy of the inner-form relative factor at infinity

`Arch.Weil.innerFormRelativeFactorConjugacy` proves
[`InnerFormRelativeFactorConjugacyStatement`](ArchInnerFormStatements.md),
the inner-form comparison of Langlands and Shelstad, *On the definition
of transfer factors* (1987), §4.1.C. For ordinary endoscopic data and a
fixed twisting cochain, keep the reference pair fixed. Two witnessed
values agree when the first endoscopic point is replaced by an
$H(K)$-conjugate in $H(F)$ and the first inner-form point by a
$G'(F)$-conjugate. The proof of `Inner.conjugacy` separates these changes.

## Changing the endoscopic point

`stable_inner` uses the two witnesses and strong regularity to bound the
centralizers of the two endoscopic points by their respective tori.
The [re-embedding argument](WeilLocalConjugacyProof.md) then realizes the
new point on the old abstract torus by changing its inclusion into $H$.
`move_inner` transports the admissibility and dual-torus witnesses. The
root sets agree, so the factors computed from roots are unchanged.
`reembed_rel` transports the conjugator in the relative dual-element
condition in both directions. This gives the same value at the intermediate
pair, with the original inner-form point.

## Changing the inner-form point

Let $g\in G'(F)$ be the rational conjugator and let $h,d$ be the two
conjugators in the simply connected cover from the relative witnesses.
With $\pi$ the cover map, `rational_side` factors
$$
 M=\pi(d)\psi(g)\pi(h)^{-1}=s\pi(k)
$$
with $s$ in the new torus over $K$. Thus $\pi(k)$ transports the images of
the points. The [quasi-split transport calculation](ArchInnerTransport.md)
gives a multiplier $w$ from the cocycle $A_\sigma=k\sigma(k)^{-1}$ in
the new preimage torus. On the reference side `one_side` gives a cocycle
$A'$ and multiplier $w'$, since the reference point can still have
different choices in the two witnesses.

Write $z,t$ for the old and new quotient cocycles and $p,p'$ for the
first and second maps into the new quotient. The changes of tori descend
to $m$ between quotients, and [`dual_pullback`](ArchInnerIndependenceProof.md)
identifies the corresponding characters. If $B$ is the new first twisted
coordinate divided by the transported old one, the pointwise relation is
$$
 t=m(z)\,p'(A')\,p(B)^{-1}.
$$
The kernel description of the quotient makes $p$ injective on points.
Hence `recover` deduces both the cocycle identity and local constancy of
$B$ from this equation, without requiring either twisted coordinate to be
a locally constant cocycle on its own.

By rationality of $g$ and the twisting relation, `mapped_rational` shows
that $A$ and $B$ have equal classes after projection to the new torus.
The factor $s$ in $M$ accounts for the coboundary. By
[`fixed_lift`](ArchLocalConjugacy.md) the character used on the preimage
torus comes from a fixed dual element of the torus. Functoriality and
uniqueness of the sign pairing therefore give the same value $w$ for
$B$ as for $A$. Here the proof uses `Arch.torusDuality`. The displayed
cocycle identity now multiplies the relative pairing by $w'/w$, cancelling
the change $w/w'$ in the quotient of quasi-split parts.
