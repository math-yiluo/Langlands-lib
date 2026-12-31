# Permutation of the inducing components

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, pp. 329–332, uses the permutation of irreducible
components by an operator implementing an automorphism, and conjugacy
of the components on restriction. `CyclicOrbitStatement` gives these
two ingredients for the calculations (6) and (7).

A `CyclicOrbit.Decomposition` is an equivariant linear identification $E$
with a finite product of irreducible complex representations, with zero
intertwining spaces between distinct factors. If $B$ is an invertible
linear operator satisfying $B\pi(g)=\pi(\alpha(g))B$ for an automorphism
$\alpha$, there is a unique permutation $\sigma$ of the factors such that
$$
\sigma(j)=k\quad\Longleftrightarrow\quad
\exists\, A:W_j\xrightarrow{\sim}W_k,\qquad E_k B=A E_j .
$$
This is `Decomposition.Transports`. The space $W_j$ may be infinite
dimensional. The coordinate formula gives the permutation law on values
used in `PermutedCharts`.

For an irreducible admissible representation $\rho$ of $H$ and a normal
subgroup $N$ with finite cyclic quotient, such coordinates exist on
restriction to $N$, with at least one summand. For each $j,k$, some
$B=\rho(g)$ carries $j$ to $k$ in the displayed sense. This derived
statement treats the intermediate subgroup containing the center.
It concerns algebraic decompositions and requires no Haar measures.
