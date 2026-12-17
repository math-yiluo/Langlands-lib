# Existence of a finite type group quotient

`LatticeGroupExistenceStatement` states the representability step for the
group in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§8.1.9–10, pp. 138–139 and Proposition 8.1.13, p. 140. The module
contains no proof.

Suppose $G$ is a commutative group scheme locally of finite type over
a finite field $k$. Let $L$ be a discrete torsion-free étale subgroup
over $k$ whose geometric points form a component lattice. The statement
asserts the existence of a commutative group scheme $Q$ over $k$, locally
of finite type and quasi-compact, and a homomorphism $G\to Q$
representing the fppf sheaf quotient for translation by $L$.

Here is the geometric reason for this formulation. The neutral group
$G^0$ has torsion geometric points, so the lattice embeds into the
geometric component group. Over the algebraic closure each coset of its
image contributes one translate of $G^0$ to the quotient. There are
finitely many cosets. For an orbit of length $d$ choose a lift $g$ of
one coset. Then $\sigma^d(g)g^{-1}$ differs from a unique lattice
element by a point of $G^0$. Lang's theorem for $\sigma^d$ allows a
change of $g$ by a neutral point so that $\sigma^d(g)g^{-1}$ itself
lies in the lattice. This gives equivariant origins modulo $L$ and hence
a model of the quotient scheme as $G^0$ times the finite étale scheme
of cosets. The group structure comes from the quotient, with no
splitting as groups required.

Representability of the quotient of a scheme acted on by $G$ is a
separate assumption in Hypothesis 8.1.9(3).
