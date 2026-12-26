# Local height coefficients modulo central heights

In Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
printed pp. 56–57, the unnumbered local estimate following the fibre
integral is on $\mathfrak a_{M,v}/\mathfrak a_{Z,v}$. On p. 57,
after the elliptic expansion and the application of Corollary 3.2,
the compact term has compactly supported coefficients on that quotient.
The following gives the algebraic descent and finite support for the
height-slice model. It uses the central test convention of Arthur,
*A stable trace formula I*, §1, pp. 13–14, as in `CentralTest`.

Write $H(g)=b_0+L(g)$ for the affine height of `D` with values in $B$.
`centralPeriods D Z` is the image $L(Z)$. `IsHeightProjection D Z q`
means that two heights have equal $q$-image exactly when one is obtained
from the other by adding $L(z)$ for some $z\in Z$. This holds for the
canonical projection to $B/L(Z)$ by the quotient group equality criterion.
It also identifies membership in the central saturation of a singleton
with equality in quotient coordinates. No torsion-freeness of the quotient
is assumed.

Let $\phi\in\texttt{centralAc}\ D\ Z\ \zeta$, and put
$\phi_x=1_{H=x}\phi$. Each $\phi_x$ is an ordinary compact test.
`leftTranslate_slice` proves
$$
\ell_z\phi_x=\zeta(z)\phi_{x+L(z)},\qquad
(\ell_z f)(g)=f(z^{-1}g).
$$
Evaluate both sides at $zg$. The height gains $L(z)$ and the value
of $\phi$ gains $\zeta(z)^{-1}$. Thus if the distribution $U$ satisfies
$U(\ell_z f)=\zeta(z)U(f)$, cancellation gives equal slice values at
all heights in a fibre. For a section $s$ of $q$, `quotientCoefficient`
is $a\mapsto U(\phi_{s(a)})$. Its pullback along $q$ is $x\mapsto U(\phi_x)$,
and `quotientCoefficient_eq` proves independence of $s$ under this
matching character hypothesis.

If $\phi$ is compactly supported modulo $Z$, take compact $C$ with
$\operatorname{tsupp}\phi\subset ZC$. The support of the coefficient
is contained in $q(H(C))$, finite by local constancy of $H$. Indeed a
nonzero value at height $s(a)$ must occur at some $zc$ with $c\in C$,
forcing $a=q(H(c))$. This argument works for every $U$ at a fixed
section. All values use precisely the given distribution on compact
tests. Identification with integrals against a separately normalized
quotient Haar measure would require measure compatibility.
