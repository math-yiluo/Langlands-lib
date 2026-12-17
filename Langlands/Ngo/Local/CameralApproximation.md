# Approximation of cameral covers on a disc

In B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), Lemma 3.5.2 on p. 44 compares two pullbacks
of the Cartan cover in the diagram on p. 43. The ground field $k$ is
finite. The characteristic convention of §1.1, p. 8, is expressed by
`GoodCharacteristic k b` for the chosen base of the root datum. Over a
finite field the characteristic is positive, so the relevant inequality
is $p>2h$.

## The parameter and its cover

Write $O_v=k_v[[t]]$ for the power series ring over a finite extension
of $k$ and $F_v=k_v((t))$ for its fraction field. `discStructure` and
`discGenericPoint` are the spectrum maps for $k\to O_v$ and $O_v\to F_v$.
Take the twists of the Cartan and its quotient over $S=\operatorname{Spec}O_v$
from §1.3.3, p. 11. `ToralTwist` specifies the two spaces, the cover
$\pi:\mathfrak t\to\mathfrak c$ and the discriminant by their descriptions
in étale frames. The torsor acts through automorphisms of the root datum.
The outer twist in §1.3.3 uses the action of the pinning-preserving
automorphisms. The formulation here allows any action through root
datum automorphisms since the same twisted cover and its regular
open are defined for these actions.

For a given twist $A$, the finite étale group scheme in `W : A.Weyl`
has the Weyl group as its constant model in each frame. Its change of
frame is induced by the action on the root datum. Its action on the
Cartan is the ordinary Weyl action in those same frames. Thus the
statement allows a nonconstant unramified Weyl group over the disc.
It applies to every realization of these twists. The separate existence
statements for the affine twists, their maps and the twisted Weyl group
are `AffineTwistStatement`, `TwistMapStatement` and
`ToralTwistWeylStatement`. `ToralTwist.exists_of_descent` gives the
Cartan and quotient from the first two.

An integral parameter $a$ is a section of $\mathfrak c\to S$, written as a
morphism from the identity object in the slice over $S$. `GenericallyRegular`
expresses $a\in\mathfrak c(O_v)\cap\mathfrak c^{\mathrm{rs}}(F_v)$ by
factorization of the generic point of this section through the open
`ToralTwist.regular` where the discriminant is invertible. The cameral
cover is the scheme pullback of $\pi$ along $a$.

## The Weyl action

`CameralApproximationStatement` uses `Weyl.invariant` to restrict
the action to each such pullback. Equivariance in `IsAdicCoverIso`
means that the comparison commutes with the action on points of
every test scheme. The operation `actOnFiber` keeps the point of the
base fixed. By `cameralAction_snd` its other coordinate is obtained
by applying `W.action.act` to the Cartan coordinate. This follows
by computing both projections of the map to the product over the
disc in `overFiberOperation`. In particular the test uses all sections
of the twisted group after base change.

## Precision and compatibility

`DiscCoverApproximation` first quantifies over $N_1>0$, then chooses
$N>N_1$ before quantifying over finite extensions $k'/k$ and the new
parameters $a'$ congruent to $a$ modulo $t^N$. The ring of the extended
disc is $O_v\otimes_k k'$. All the comparisons use this entire ring,
including every component when $k_v\otimes_k k'$ splits. The comparison
has source the cover at $a'$ and target the cover at the extension of
$a$. The latter is the base change of the original cover by
`isPullback_restrictCover`.

For use with §3.5.1 the formulation includes the consequence of pulling
back the comparison along every further base morphism. On the quotient
by $t^{N_1}$ the parameters coincide by
`discReduction_eq_of_le`, and `discReduction_iso_eq` identifies the
restricted comparison with the isomorphism from that equality. The same
holds at every smaller positive exponent. The index in `IsAdicCoverIso`
is one less than the exponent.
