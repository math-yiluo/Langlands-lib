# The rational pairs at the identity of $\mathrm{SU}(3,1)$

`Langlands.Stabilization.Descent.unitaryDescent` proves
[`UnitaryDescentStatement`](UnitaryDescent.md). It specializes the bijection
in the proof of (4) of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.8.4, pp. 920–921. The two conditions
on pairs are the rational versions of VII.5.4 (1)–(2), p. 818, with the
local parametrization in (4), p. 819 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

Fix the frame, the transporter $x$ and the positive parameter $p$ with
`Readout (unitaryPoint C) x p`. Write $\psi$ for `geomIso C.D.groupIso`,
$\phi$ for the twisted-space map and $q=x\phi(1)x^{-1}$ for `C.q x`.
Thus $(1,x)$ satisfies both conditions of `C.rationalPairs q p`.

## Keeping the same positive parameter

First, `connected_of_fixed` shows that every geometric element fixing $q$
belongs to its connected centralizer. Choose $b$ lifting the basis change
$g(a)$ of [UnitaryTransportProof](UnitaryTransportProof.md). Conjugation by
$u=bx^{-1}$ carries $q$ to $q_b=C.q(b)$ and identifies the connected
centralizers by `MW.Neutral.conjugation`. If $t$ fixes $q$, then $utu^{-1}$
fixes $q_b$. In the matrix coordinates $m$, we have $m(q_b)J=dJ=S$.
By `Chart.m_conj_mul_J`, the fixed-point equation says that
$M=m(utu^{-1})$ satisfies $MSM^{\mathsf T}=S$. Since $\det M=1$,
[`Chart.mem_connectedPoints_iff`](UnitaryCentralizerProof.md) gives the
required membership at $q_b$. Transporting back removes any restriction
on $x$.

Now suppose a rational semisimple $r$ and a transporter $z$ also satisfy
$z\phi(r)z^{-1}=q$. Write $a_x$ and $a_z$ for their respective translated
cochains at the pairs $(1,x)$ and $(r,z)$. By `twistedInnerForm_forall`,
both satisfy the descent law at $q$. Cancelling the common central factor
in that law gives, for each $\sigma$,
\[
 a_z(\sigma)^{-1}q a_z(\sigma)=a_x(\sigma)^{-1}q a_x(\sigma).
\]
Consequently $a_x(\sigma)a_z(\sigma)^{-1}$ fixes $q$ and belongs to the
connected centralizer. For each normalizer lift $n$ witnessing the given
readout, the new discrepancy
\[
 n a_z(\sigma)^{-1}=(n a_x(\sigma)^{-1})(a_x(\sigma)a_z(\sigma)^{-1})
\]
also belongs to that subgroup. The torus representative and the based
condition are unchanged since $q$ is unchanged. Thus `readout_of_translate`
uses the very same lifts for $p$ before any Weyl quotient. This argument
requires no special prenorm.

## The bijection and the base class

Let $D$ be `C.inclusion`, the global inclusion induced by `stableι` in
[PlaceDescent](PlaceDescent.md), and put $E(y)=y^{-1}\theta(y)$.
For $c=y\sigma(y)^{-1}$ we have
\[
 E(y)=\sigma(y)^{-1}E(c)\theta(\sigma(y)),\qquad
 \sigma(E(y))=E(\sigma(y)).
\]
Hence $\sigma$ fixes $E(y)$ exactly when $c$ centralizes the twisted
identity. The full and stable centralizers have the same geometric image
by `Chart.geomStable_eq_full`. Taking all $\sigma$ and applying
`InnerFormTransport.exists_geometricPoint_iff` proves `mem_Y_iff`.
In particular, $y\in D.Y$ exactly when $E(y)$ descends to a rational point
$r_y$. It is quasi-semisimple by `EllipticTransport.quasiSemisimple` and
`C.ss`.

By `PrenormTransport.phi_endpoint`, translating $E(y)$ by $x\psi(y)$ gives
$q$. Translation is injective, so this equation characterizes $E(y)$
(`translate_iff`). The readout calculation therefore gives the map
\[
 y\longmapsto (r_y,x\psi(y)).
\]
The second coordinate determines $y$ uniquely. Conversely, given a pair
$(r,z)$, take $y=\psi^{-1}(x^{-1}z)$. The translation condition identifies
$E(y)$ with the geometric point of $r$, so $y\in D.Y$. Injectivity of
extension to geometric points gives $r_y=r$. These two arguments give
the equivalence via `Equiv.ofBijective`.

At $y=1$ the formula gives $(1,x)$. Finally,
[`Chart.returns_iff_doubleClass`](UnitaryRationalFibreProof.md) applies to
this same inclusion because its image is the full centralizer. Thus $r_y$
is rationally conjugate to the twisted identity exactly when the double
class of $y$ equals that of $1$.
