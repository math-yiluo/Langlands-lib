# Diagonal representatives for the hyperbolic plane

`Langlands.Hecke.UnitaryCongruence` connects a rank-one quadratic transversal calculation with the matrix escape criterion. The choice of the two representatives and the order of multiplication come from the [ramified example](../../../notes/renard/v53-subalgebra-finiteness-counterexample.md).

## Uniformizer powers

For the split torus $\mathbf G_m$ with roots $\pm 2$, `gmChamber` takes the identity cocharacter and the square character. `SplitDiagonal` says that the matrix of a scalar unit $t\in F^\times$ is $\operatorname{diag}(t,t^{-1})$ after mapping scalars into the coefficient field $E$. Write $\pi$ for the chosen uniformizer of $F$. The lattice equivalence with $\mathbf Z$ makes the pairing of the square character with the cocharacter $n$ equal to $2n$. Nonnegative pairing thus gives a natural number $n$. The lattice section is a homomorphism and sends the identity cocharacter to $\pi$, hence sends $n$ to $\pi^n$. Under the hypotheses that conjugation fixes the scalars and $|\pi|<1$ in $E$, `splitSection` gives the bounds required by `Chamber.basis`.

## Escape from the dominant split generators

For a centralizer datum $Z$ and $w\in E^\times$, `TwoRepresentatives` specifies the conclusion needed for each continuous multiplicative identification $e:E^\times\simeq Z(F)$ respecting split scalars. It requires chamber compatibility of $\{1,e(w)\}$ and equality of the dominant part of $C_0$ with the range of $n\mapsto e(\pi^n)$ for $n\in\mathbf N$.

`escaping_of_two` constructs the identification. The centralizer inclusion $j$ is a closed immersion, hence induces an embedding on rational points. The represented subgroup and the minimal Levi comparison identify its range with the diagonal. The inverse of the first diagonal entry map from [the rank-one calculation](UnitaryRankOne.md) gives the continuous equivalence $e$. The factorization of the split torus inclusion through $j$ and the first entry of the split diagonal give compatibility on scalar units.

Thus $j(e(\pi^n))$ has matrix $\operatorname{diag}(\pi^n,\pi^{-n})$, and $j(e(w))$ has matrix $\operatorname{diag}(w,\sigma(w)^{-1})$. The former matrices exhaust the dominant split set and have upper right entry zero and first entry bounded by one. Both kinds occur in the generator set since both factors contain one. Under $|2|<|w\sigma(w)|<1$ and $|\pi|<1$, `Plane.Realized.escape` proves [the compact support escape condition](UnitarySpecialCompact.md).
