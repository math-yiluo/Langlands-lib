# The component index in a twisted orbital integral

`Langlands.Endoscopy.SimultaneousTransfer.centralizerIndex` proves
[`CentralizerIndexStatement`](Centralizer.md#relative-measure). Write
$Z=Z_G(p)$ for the full centralizer of the point $p$ in the twisted space,
$H\le Z$ for the supplied subgroup, and $O_H$ and $O_Z$ for the corresponding
character-weighted orbital integrals. The theorem gives

$$
\pi_*\nu_H=k\nu_Z,\qquad k^{-1}O_H=O_Z,\qquad
Z\not\subseteq\ker\omega\ \Longrightarrow\ O_H=0,
$$

where $\pi(Hx)=Zx$ and $k=\#(H\backslash Z)$.

## Counting the fiber

The subgroup and quotient measures in `OrbitMeasure` satisfy the Weil
formula for each of the closed subgroups $H$ and $Z$ with the same ambient
Haar measure. A witness of `Components` supplies a measure on $H$ viewed
inside $Z$ which transports to the given Haar measure on $H$. It makes
counting measure compatible on the finite quotient $H\backslash Z$.
Thus the fiber mass in
[`IsCompatible.map_leftQuotientProjection`](../../Analysis/Local/QuotientFiniteFiber.md)
is exactly $k$, giving the asserted pushforward.

## Comparing the integrals

Suppose $Z\le\ker\omega$. On either quotient `weightedOrbit` takes the
value $\omega(x)f(x^{-1}px)$ at the coset represented by $x$. Checking on
representatives shows that the function on $H\backslash G$ is the pullback
by $\pi$ of the one on $Z\backslash G$. The latter is continuous by the
quotient topology, since its composite with the quotient map is continuous
by continuity of inversion, the two actions, the character and $f$.
Consequently `integral_map` and `integral_smul_measure` give

$$
O_H=\int_{Z\backslash G}\omega(x)f(x^{-1}px)\,d(\pi_*\nu_H)(Zx)=k O_Z.
$$

The coset of the identity witnesses nonemptiness of $H\backslash Z$, so
$k$ is positive and cancels in $\mathbb C$.

Now suppose $Z\not\subseteq\ker\omega$. For any $z\in Z$, the hypothesis
that $z$ commutes with every element of $H$ makes conjugation by $z$ the
measure-preserving identity on $H$. Apply the
[orbital character law](OrbitalCharacter.md) to this isomorphism.
Since $z^{-1}pz=p$, the law reads
$O_H=\omega(z)^{-1}O_H$. If $O_H$ were nonzero, cancellation would give
$\omega(z)=1$ for every $z\in Z$, a contradiction. Also $O_Z=0$ by the
zero branch of `weightedOrbit`, proving the index identity in this case too.

## Relation to twisted transfer

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4, pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
use $H=G_\gamma(F)$ and $Z=Z_G(\gamma;F)$. The vanishing above includes
the case in the remark on p. 34 where $\omega$ kills $H$ but fails to kill
$Z$. Under the stated measure normalization the inverse index of p. 35
converts the $H$ integral to the $Z$ integral. The theorem deals with the
total Bochner integrals before discriminant normalization. It makes no
convergence claim and does not compare measures with the endoscopic group.
