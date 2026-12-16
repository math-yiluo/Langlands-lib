# Recognizing a prime-to-p polarization on the Witt lattice

Let $B$ be an abelian scheme over an algebraically closed field $k$ of
characteristic $p$. Fix a dual witness $Y$, a Dieudonné realization with
duality $\Delta$ and an isomorphism $i$ from the tower of the dual abelian
scheme to the Cartier dual of the tower of $B$. The characteristic and
perfectness instances come from $\Delta$. Write $W=W(k)$, $L=\operatorname{Frac}(W)$,
$M$ for the contravariant Dieudonné module of $B[p^\infty]$ and
$M_L=L\otimes_W M$.

`CrystalPolarizationLiftStatement` tests a rational polarization $\mu$
using the map $T=\operatorname{frameOperator}(i,\mu)$ from $M_L^*$ to $M_L$.
For **every** rational functional $\varphi$, assume

$$
\varphi(1\otimes M)\subseteq W \quad\Longleftrightarrow\quad
T\varphi\in 1\otimes M.
$$

Then there is a prime-to-$p$ polarization in the localized Hom group
whose rationalization equals $\mu$ itself.

This criterion reverses the integral identification in
`integralFrameOperator` and `frameOperator_baseChange`. The equivalence
tests integrality in both directions since `frameOperator_bijective`
applies to a rational polarization. No compatibility of $i$ with a Weil
pairing or choice of a marking enters the criterion.
