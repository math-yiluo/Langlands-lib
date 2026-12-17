# Which component operator is preserved by a scalar twist?

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix E.5,
p. 201, use compatibility of the Whittaker extension with the character
of a change of embedding. Section 1.4, p. 18, describes the normalization
for twisted general linear groups, including descent to a quotient.
`Langlands.Endoscopy.Principal.SpectralNormalizationStatement` isolates the
comparison on supplied extensions. It is a derived proposition target.

Use the pinned pair $(N,\psi)$, with $N$ the unipotent subgroup, preserved
by $\theta$. The continuous character $\chi=\chi_D\circ q$ is invariant
under the cyclic action and trivial on $N$. Suppose $e$ is a bounded linear
isomorphism with bounded inverse realizing
$\sigma(g)e=\chi(g)e\pi(g)$ on Hilbert spaces. Let $P,Q$ be bounded-operator
semidirect product representations restricting to $\pi,\sigma$. Write
$B=P(1,a)$ and $C=Q(1,a)$, where $a$ generates the actual cyclic group and
acts as $\theta$. The inputs permit either of the following comparisons.

## Whittaker model or descent from one

`WhittakerDescent` uses a representation $\rho$ on a complex vector space
$V$, a nonzero equivariant functional $\ell$ there and an equivariant map
$j$ into the space of $\pi$ with dense range. On the twisted module use
$ej$ and the same functional. The operators $T,U$ on $V$ separately satisfy
the `WhittakerTwist` equations for $\rho$ and $\chi\rho$. The normalization
on the two summands means
$$
 Bj=jT,\qquad Cej=ejU.
$$
One may use the inclusion of smooth vectors for a generic member, or a
quotient map followed by such an inclusion as in the standard module
construction. The latter requires identification of the twisted quotient
map with $ej$ up to a nonzero scalar, which cancels from the displayed
relation. The functional need not descend to the quotient.

`twistWhittaker` constructs the normalized operator on the twisted module
with exactly the original linear map. The proof uses triviality on $N$ via
`Whittaker.twistFunctionalEquiv`, then moves the invariant scalar through
$T$. The input includes either injectivity of the original coefficient map
or scalarity of all equivariant automorphisms of $\rho$. Indeed $U$ also
intertwines the original action by cancellation, so `WhittakerTwist.unique_op`
applies in the first case. In the second, $T^{-1}U$ is scalar and fixes the
nonzero functional, forcing scalar one. Thus the equations give $Ce=eB$
on a dense subspace. Boundedness extends this to the Hilbert space.

For real groups the functional in this application should be continuous
on smooth vectors with their smooth topology. The comparison uses only its
linear equations there. `Langlands.Endoscopy.Real.WhittakerNormalizedExtensionStatement`
formulates the separate existence and recognition result for smooth finite
actions with stability, irreducibility, unitarity and a one-dimensional
continuous Whittaker space. None of these existence assertions is deduced
from the algebraic equations here.

`glWhittakerCoset` proves the coefficient formula with the signed
`glTwist`, the upper unipotent subgroup in rank $n+1$, its standard
character and $q=\det$. Choose the additive character for the pinned stable
datum in the application. For a determinant twist invariant under `glTwist`,
`Whittaker.determinantCharacter_unipotent` supplies triviality. Applying
`Whittaker.twistFunction_coefficient` to $Tx$ evaluates the new coefficient
at $\delta$ as $\chi_D(\det\delta)$ times the old one, with the same
normalized operator. This includes the identity field involution.

## Extra input for other summands

`ScalesIntertwiners` describes a normalization by a scalar coordinate $l$
on the line of bounded $\theta$-intertwiners. It requires that every such
operator be a multiple of $B$ and $l(B)=1$. Only the restriction of the
linear form to that line is used. The analogous target coordinate $m$ has
$m(C)=1$. Here $B,C$ intertwine by the semidirect product law. For a member
without a Whittaker model or a compatible descent, `CompatibleScales` requires
the extra packet input
$$
 m(eXe^{-1})=l(X)\qquad\text{for every }\theta\text{-intertwiner }X.
$$
The actual packet normalization must supply these coordinates and verify
compatibility. This condition contains the scalar comparison on the lines.
It cannot be inferred from stability or from a vanishing Whittaker space.
For $X=B$, the transported operator intertwines by invariance of $\chi$,
so the specified scale forces it to be $C$.

## Result of the reduction

The target gives $Ce=eB$ and the comparison on every component
$Q(p)e=\widetilde\chi(p)eP(p)$. The second follows by generation and the
restriction equation. The group law already imposes the order relation on
the two operators. The statement neither constructs arbitrary packet
normalizations nor requires a Whittaker functional on every summand.
