# Changing a transporter by rational conjugation

`Langlands.Endoscopy.TwistedConjugacy.transporterChange` proves
[`TransporterChangeStatement`](../TwistedConjugacy.md) directly from the
right conjugation law and the definition of nonabelian cohomology.

Fix a `Datum` with base point $\delta$ and full centralizer $C=Z_G(\delta)$.
Write $p_g=g^{-1}\delta g$ for the endpoint of $g$. Suppose $x,y$ have
rational endpoints and $r\in G^\Gamma$ satisfies $r^{-1}p_xr=p_y$.
By `TwistedSpace.conj_mul`, this says $p_{xr}=p_y$. Conjugating both
endpoints by $(xr)^{-1}$ gives
\[
 p_{y(xr)^{-1}}=p_{(xr)(xr)^{-1}}=\delta.
\]
Thus $c=y(xr)^{-1}$ belongs to $C$, and $y=cxr$.

For each $\sigma\in\Gamma$, compute the values of `Datum.transporterCocycle`
in $G$. Since $\sigma(r)=r$, we have
\[
 \begin{aligned}
 z_y(\sigma)&=y\sigma(y)^{-1}\\
 &=cxr\,r^{-1}\sigma(x)^{-1}\sigma(c)^{-1}\\
 &=c\,z_x(\sigma)\,\sigma(c)^{-1}.
 \end{aligned}
\]
`Subtype.ext` makes this an equality in $C$, whose action is restricted
from $G$. The cancellation does not require $C$ to be commutative.

The relation `cohomologySetoid` takes $z_x$ to $z_y$ when
$z_y(\sigma)=a^{-1}z_x(\sigma)\sigma(a)$ for one $a\in C$ and every
$\sigma$. Taking $a=c^{-1}$ gives exactly the computed identity.
`Quotient.sound` gives equality of classes in $H^1(\Gamma,C)$, hence
`Subtype.ext` gives equality of the two invariants in the fibre over the
neutral class in $H^1(\Gamma,G)$. In particular, taking $r=1$ shows that
the invariant is independent of the transporter to a fixed endpoint.
