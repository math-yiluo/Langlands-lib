# Geometric characters detect the positive subgroup

Let $T$ be an affine torus over a nonarchimedean local field $F$ of residue
characteristic $p$. Write $v$ for the multiplicative valuation
`sepClosureValuation F` on $F^{\mathrm{sep}}$.
`TorusPositiveCharactersStatement` asserts, for each $t\in T(F)$, that

$$
 t^{p^n}\longrightarrow 1
 \quad\Longleftrightarrow\quad
 v(\chi(t)-1)<1\quad\text{for every character of }T_{F^{\mathrm{sep}}}.
$$

On the left the topology is the rational point topology. On the right
`rationalExtend` first takes $t$ to the base change, and
`rationalCharacterEval` evaluates the character there. The inequality says
that the resulting scalar is a unit reducing to $1$. In particular this
describes the subgroup `torusPositive` used in `ReductionHaar` by tests on
the split torus. There is no tameness hypothesis in this equivalence.

The motivation is the torus specialization of the reduction kernel in
Waldspurger, *Endoscopie et changement de caractéristique*, §§2.2–2.3,
pp. 18–19, and §3.1.1 (1), p. 29. The assertion is a consequence of the
point topology, splitting over the separable closure and the behavior of
principal units under $p$-power iteration. It concerns the kernel and makes
no assertion about surjectivity onto residue points.
