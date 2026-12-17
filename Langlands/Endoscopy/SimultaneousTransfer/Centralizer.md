# Index and character in a twisted matching term

Let $B$ be a [twisted space](../TwistedSpace.md) for $G$, let $p$ be a
point, and put $Z=B.\mathrm{centralizer}(p)$. In Mœglin–Waldspurger (MW),
*Stabilisation de la formule des traces tordue*, vol. 1,
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
I.1.1 pp. 2–3, I.1.3 p. 5 and I.2.4 pp. 34–35, the group here is $G(F)$,
$Z=Z_G(p;F)$ and $H=G_p(F)\le Z$ consists of the rational points of
the algebraic identity component. In particular $H$ need not be connected
in the topology on rational points. These statements apply to supplied
subgroups. They do not construct the algebraic identity component.

## Integrand and transport

`OrbitMeasure dg H` records closedness of $H$, a bi-invariant Haar measure
$dh$ and a [compatible measure](../../Analysis/Local/QuotientMeasure.md)
$\nu_H$ on $H\backslash G$. The quotient has its Borel structure. For
$\omega:G\to\mathbb C^\times$ and $f:X\to\mathbb C$, `weightedOrbit`
uses $\omega(x) f(x^{-1} p x)$ on $Hx$ if $H\le\ker\omega$. Conjugation
by $hx$ gives the same point as conjugation by $x$, and multiplicativity
of the character gives the same weight. Otherwise `weightedOrbit` is zero.
`orbital` integrates this function against $\nu_H$. Write $O_H(p,f)$ for
the result, with $B,\omega,dg,dh$ understood. MW's $I$ additionally
multiplies by $D^{\widetilde G}(p)^{1/2}$. The integral is the total
Bochner integral. Linearity in $f$ on a test space requires convergence,
which these statements do not establish.

`OrbitalCharacterStatement` asks for the change of representative in a
locally compact second-countable topological group with Borel structure
and Haar measure $dg$. Put $p'=g^{-1}pg$. Given the measure-preserving
subgroup isomorphism $h\mapsto g^{-1}hg$ from $H$ to $J\le Z_G(p')$,
the required identity is

$$O_J(p',f)=\omega(g)^{-1}O_H(p,f).$$

This is the change of variable $Hx\mapsto Jg^{-1}x$ of
[quotient transport](../../Analysis/Local/QuotientConjugate.md).
It applies also when the character is nontrivial on the integrating
subgroup. For one fixed auxiliary point $\delta_1$, extend the factor
$\Delta(p)=\Delta_1(\delta_1,p)$ by zero off the matching set. The
assumed character law $\Delta(g^{-1}pg)=\omega(g)\Delta(p)$ is the
$c_1=1$ case of MW I.2.1 p. 28. The statement requests both that
$\Delta(p)\ne 0$ forces $Z\le\ker\omega$ and that $\Delta O$ is
unchanged under the above substitution. The first follows by considering
$g\in Z$, the second by cancellation. This does not compute the factor.

## Relative measure

`Components` compares the two subgroup measures with a third measure on
$H$ viewed as a subgroup of $Z$. This measure transports to $dh$ and
gives counting measure on the finite quotient $H\backslash Z$ by the
Weil formula for $Z$. Put $k=\#(H\backslash Z)$, the `componentIndex`.
`CentralizerIndexStatement` takes a Hausdorff group as above, a topological
twisted space, and assumes that every element of $Z$ commutes with $H$.
This follows from abelianness of the full centralizer at a semisimple
strongly regular point. The requested pushforward is

$$ (Hx\mapsto Zx)_*\nu_H=k\nu_Z. $$

It is the [finite fiber formula](../../Analysis/Local/QuotientFiniteFiber.md)
with counting measure. For continuous $f$ and continuous complex-valued
character the statement asks for vanishing of $O_H$ if $\omega$ is
nontrivial on $Z$, and for $k^{-1}O_H(p,f)=O_Z(p,f)$ in all cases.
The vanishing is suggested by the transport formula with $g\in Z$ and
the identity on $H$. When $Z\le\ker\omega$, the integrand pulls back
from $Z\backslash G$. Thus at a matching point the factor $k^{-1}$ of
MW p. 35 converts precisely the connected-centralizer integral to the
full-centralizer one under this normalization. The separate discriminant,
$d(\theta^*)^{1/2}$ and the local comparison with the endoscopic
centralizer measure remain part of the matching formula.
