# Rescaling the pinning in the splitting invariant

`SplittingScalingStatement` isolates the change of splitting used in AGIKMS,
Appendix D.3, proof of Lemma D.3.1, pp. 186–187. There the comparison with
a change of $a$-data is attributed to Kaletha, Lemma 5.1. Here the comparison
is formulated at the level of the explicit Langlands–Shelstad cocycles.

Let $K/F$ be a field extension of characteristic zero and $G$ an affine
group scheme locally of finite type over $F$, equipped with rational
splitting data $d$. Let $i:T\to G$ be a maximal torus. For a Weyl-invariant
family of units $b_j$ on the pinned roots, take a pinning on the same
based datum whose simple vectors are $b_a X_a$. Write $q$ for the result
of replacing the pinning in $d$. Suppose $B$ assigns units to the characters
of $T_K$ and takes the value $b_j$ on each root transported from $j$ by
any isomorphism induced by conjugation over $K$.

For any coefficient family $A$ on these characters, a cocycle satisfies
`IsSplittingCocycle` for $(q,A)$ precisely when it satisfies it for
$(d,AB)$. The same equivalence holds for `IsSplittingInvariant` on each
cohomology class. The products are pointwise. This calculation only
uses rationality of $d$. Admissibility of the coefficients as $a$-data
and rationality of $q$ are separate conditions when using the result
for $\Delta_I$.
