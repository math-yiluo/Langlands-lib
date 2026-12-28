# A finite type group scheme for the degree-zero components

Let $G$ be a commutative group scheme locally of finite type over a field $k$. Suppose the geometric component quotient of $G$ is identified by a group isomorphism $e$ with the cocharacter coinvariants $V=Y_m$ of a monodromy action $m$. We use the [integral degree map](ToralMonodromyDegree.md)
$$
d:V\longrightarrow \operatorname{Hom}(X^m,\mathbf Z),
$$
where $X$ is the character lattice. This setting allows a free part in the component group, as occurs when using the full Picard group for a torus with rational characters.

## The group

The lattice calculation gives a finite kernel of $d$. Let $n=|\ker d|$. Then $nv=0$ exactly when $d(v)=0$. In one direction this follows from torsion-freeness of the target and positivity of $n$. In the other it is Lagrange's theorem inside the kernel.

`ToralMonodromy.degreeGroup` is the [open and closed subgroup](ComponentPowerSubgroup.md) $[n]^{-1}G^\circ$ defined over $k$. Let $c$ be the projection of geometric points onto the component group of $G$. A point belongs to this subgroup exactly when $d(e(c(x)))=0$, by the power criterion just proved. The homomorphism `degreeCoordinate` is the restriction of $e\circ c$. It has image $\ker d$ by surjectivity of $e\circ c$, and its kernel is the geometric points of the subgroup's own neutral component by reflection of neutrality for open and closed immersions.

## Quasi-compactness

`ComponentPower.quasiCompact_of_finite` shows that a commutative group scheme locally of finite type over a field is quasi-compact if its geometric component quotient is finite. Over an algebraically closed field each component contains a rational point. Translate the identity component by one such point in each component. These translates cover the scheme because translation acts on the component set by a permutation carrying the neutral class to the class of the chosen point. The neutral component is quasi-compact by the [connected group calculation](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md). A finite union of its translates is quasi-compact. Over an arbitrary field, identify the geometric quotient with the components after base change to an algebraic closure, then use surjectivity of the projection to descend compactness of the underlying space.

For the degree group, the first isomorphism theorem identifies its geometric component quotient with the finite image of `degreeCoordinate`. The criterion therefore gives `degreeGroup_quasiCompact` and, together with local finite type, finite type over $k$.

## Frobenius

Over a finite field suppose geometric Frobenius on components corresponds via $e$ to an automorphism $\tau$ of the datum, in the sense of the projection $Y\to V$. The inclusion of the degree group commutes with coefficient automorphisms, so the compatibility restricts to that subgroup. This gives `degreePresentation`, with the precise kernel, image and Frobenius identities for the [calculation of twists](DegreeZeroTwists.md).
