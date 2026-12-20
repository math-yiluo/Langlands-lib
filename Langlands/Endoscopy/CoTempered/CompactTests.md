# Compact tests on flat families

This construction relates the compact picture of normalized induction to the
regularity of the operators in AGIKMS, Theorem 6.5.1, Steps 2 and 4 (pp. 115–117).
The algebraic extension of coefficient tests is a way to use the same notion of
regularity for the individual operators and their composites.

For a `Series` with compact open subgroup $K$, let $i_s$ denote restriction of
a section to $K$. Its values are functions with values in the fixed carrier of
the inducing representation. The compact picture equivalence gives injectivity
of $i_s$. The chart $C_{s,t}$ satisfies $i_t C_{s,t}=i_s$. Choose a linear
left inverse $p_t$ of $i_t$. The extension `extendDual` of a functional $l$
on the fiber at $t$ is $l\circ p_t$. On a section $v$ at $s$ it satisfies

$$
(l\circ p_t)(i_s v)=l(C_{s,t}v).
$$

For a complex parameter, `flat_chart` and `exists_flat` give a flat family
through any section at any parameter $z$ by applying $C_{z,s}$. Conversely,
`eq_chart` recovers each flat family from its value at $z$ using injectivity
of restriction. Here flatness is `GenericIntertwining.Flat`, meaning constant
restriction to $K$.

For two such series and a family of intertwiners, `holomorphic_iff` equates
`Charts.Holomorphic` with analyticity at zero of all target compact restriction
coefficients on flat source families. One direction applies a functional on
functions on $K$ after $i_0$. The other uses the extension above with $t=0$.
Neither direction requires admissibility. Both tests use algebraic duals.
