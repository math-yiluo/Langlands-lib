# Kottwitz value of the inertia-equivariant permutation point

`ArithmeticComparison.frobenius_value` computes the point needed in the
arithmetic Frobenius comparison of `ArithmeticTorusClass`. It is a consequence
of the norm characterization of the torus Kottwitz homomorphism in
`Geometry.Building.Kottwitz.TorusMap` and the permutation formula of
`ArithmeticTorusExplicit`. It applies to any coefficient family satisfying
the two hypotheses below.

Write $\Omega=F^{\rm sep}$ and $K=\Omega^I$ for the inertia fixed field.
Let $E/F$ be a finite Galois splitting field for $T$, let $G=\operatorname{Gal}(E/F)$,
and let $E\subseteq L\subseteq KE$ with $L/F$ Galois. Take a cocharacter
$x$ over $E$ and a family $Q_g\in L^\times$ indexed by $G$ such that

* $Q_{i|_E g}=i(Q_g)$ for every $i\in I$,
* $\prod_{g\in G} Q_g$ and a uniformizer $\pi\in F^\times$ of normalized additive
  order one have equal spectral valuation in $\Omega$.

Then the geometric point $\prod_{g\in G}(g x)(Q_g)$ is the image of
$t\in T(K)$. Its Kottwitz value is the inertia projection of a geometric
cocharacter $y$ whose class in full Galois coinvariants is that of $x$.

## A norm over the maximal unramified field

Set $M=KE$. The proof of `compositum_exists` adjoins a primitive element of
$E/F$ to $K$, so $M/K$ is finite Galois. Lifts of $J=\operatorname{Gal}(M/K)$
to $\Omega$ lie in inertia. Their restrictions to $E$ give an injection
$J\hookrightarrow G$ because fixing $K$ and $E$ fixes $M$. The lemma
`inertia_cosets` chooses a right transversal $R$ so that $(j,r)\mapsto j r$
identifies $J\times R$ with $G$.

The point $t$ is the relative torus norm of $\prod_{r\in R}(r x)(Q_r)$
over $M$. In `norm_expansion` the product of conjugates is calculated on
the coefficient tensor by `coefficientEvaluation_map_galois`. Inertia
equivariance and `inertia_orbit` identify each transformed tensor with the
term indexed by $j r$. This recovers the whole permutation point over $M$.
The lemma `extend_permutation` compares the evaluations over $L$ and $M$
by extending both to $\Omega$.

## Normalization and sign

The normalized valuation on $M$ is the normalized valuation on $K$ composed
with the field norm (`valuation_norm`). Indeed, `intermediateValuation_norm`
gives equivalence with the spectral valuation. Surjectivity follows from
`unramifiedClosure_hasDimensionLEOne` applied to $M/K$, so uniqueness of the
integer normalization gives equality. Now

$$
N_{M/K}\!\left(\prod_{r\in R}Q_r\right)=\prod_{g\in G}Q_g.
$$

By the valuation hypothesis and compatibility with the ground field,
`sum_order_one` gives $\sum_{r\in R}\operatorname{ord}_M(Q_r)=1$.

In `norm_class`, `torusNormLawAt_iff` and `normLawValue_sum` give the
inertia projection of

$$
y=\sum_{r\in R}\operatorname{ord}_M(Q_r)\,\widetilde{r x},
$$

where the tilde denotes extension to $\Omega$. Each summand's cocharacter
$\widetilde{r x}$ has the same full coinvariant class as $\widetilde{x}$
by `orbit_class`. The order sum therefore gives $[y]=[\widetilde{x}]$ with
positive sign, including when the class is torsion.
