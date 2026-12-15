# Transport of normalized induced functions and Whittaker functionals

The namespace `Langlands.Endoscopy.InductionTransport` uses a topological group
$G$, an automorphism $\alpha:G\simeq G$ continuous in both directions, and
subgroups $P,Q$ with $g\in P\iff\alpha(g)\in Q$. The restriction $e:P\simeq Q$
is `Aubert.General.GroupTransport.subgroupEquiv`. The spaces of values may have
independent universes, also independent of the universe of $G$.

## The forward direction

`Change α χ η σ τ` records this subgroup correspondence and two separate equalities
$$
 \eta(e p)=\chi(p),\qquad T\sigma(p)v=\tau(e p)Tv.
$$
Here $T$ is the complex linear equivalence `value`, $\sigma,\tau$ are actual
representations of $P,Q$ and $\chi,\eta$ are smooth complex unit characters.
For a parabolic one uses the inflated Levi representation, including any unramified
twist, and the **positive** half modulus. `Change.symm` reverses the data and
`Change.trans` composes them in order of application.

`Sections χ σ` is the module of `Induction.normalizedSmoothInduced P χ σ`.
The functions satisfy $f(pg)=\chi(p)\sigma(p)f(g)$ and each has one open right
stabilizer. The action is $R(s)f(g)=f(gs)$. `Change.onValues` intertwines the
twisted inducing actions after restriction along $e$. `Change.forward` applies
`Induction.smoothInducedMap` to that intertwiner and then the inverse of
`Induction.precomposeSmoothInducedGroupEquiv`. Thus `Change.pullback` is the
representation equivalence to the target restricted along $\alpha$ given by
$$
 Df(g)=T f(\alpha^{-1}g).
$$
Indeed the two matching equalities give covariance at $e p$, and an open right
stabilizer $K$ becomes $(\alpha^{-1})^{-1}(K)$. Applying the reversed change
cancels both $T$ and the substitution. These operations use no topology on the
values and need no irreducibility, admissibility or finite length.

For closed radicals $N,N'$ carried to one another in a locally compact
nonarchimedean group, with $P,Q$ normalizing them respectively,
`Change.ofRadical` uses `Aubert.General.inductionCharacter` on both sides.
The modulus is the Haar scaling of conjugation on the radical.
`GroupTransport.closedRestrictCharacter_transport` compares the full scalings,
and `GroupTransport.closedHalfCharacter_transport` supplies the equality of
positive half characters used in the constructor. This applies whenever the
normalization is given by those radicals. No identification of arbitrary
smooth characters with Haar scalings is implicit.

## Duals and inner automorphisms

For any twisted equivalence $E:\rho\simeq\rho'\circ\alpha$ and $\alpha:U\to U'$
carrying $\psi$ to $\psi'$ in the sense $\psi'(\alpha n)=\psi(n)$,
`functionalTransport` sends $\ell$ to $\ell\circ E^{-1}$ on the full algebraic
spaces `Whittaker.functionals`. Equivariance follows by moving the action past
$E^{-1}$ and using the character equality. Precomposition with $E$ is inverse.
`Change.whittaker` uses $E=D$. The subgroup $U$ here can be the maximal
unipotent for the Whittaker datum, independently of the radical of $P$.

For $\varepsilon\in G$ and $\alpha=\operatorname{Ad}(\varepsilon)$,
`innerChange` takes $T=1$ on a common carrier with $\tau(e p)=\sigma(p)$.
`leftTranslation` applies `Induction.conjugateSmoothInducedEquiv` to the twisted
actions. It sends $f$ to $g\mapsto f(\varepsilon^{-1}g)$ and commutes with the
ordinary $G$-action. The formula for $D$ has a further $\varepsilon$ on the right.
If $\varepsilon$ only normalizes the group under consideration from outside it,
the automorphism construction still applies there. The left translation formula
requires the larger domain containing $\varepsilon$.

## Origin and scope

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, `agikms-2410-13504-v3`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Sections 1.2–1.3, pp. 16–18, give the pinned datum and normalized covariance.
Section 1.4, p. 18, specifies the direction of the twisted equivalence.
Theorem 1.8.1(1), p. 27, uses $L(\varepsilon)$ on the full orthogonal group.
The proof of Lemma 2.1.5, pp. 36–37, uses $f(g)\mapsto f(\varepsilon g\varepsilon^{-1})$
on the connected group in the reverse direction, corresponding to $D^{-1}$
with identity value map. Section 2.1, pp. 33–35, makes the full Hom space
important for disconnected groups. These constructions extract the change of
variables in the nonarchimedean setting. They do not select a Whittaker
functional, identify a Jacquet integral or normalize an intertwining operator.
