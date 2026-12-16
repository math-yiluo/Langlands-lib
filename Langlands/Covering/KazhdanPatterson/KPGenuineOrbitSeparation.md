# Separating good orbital integrals on anti-genuine tests

Consider group homomorphisms $A\xrightarrow{\kappa}E\xrightarrow{p}G$ with
$\kappa$ injective and image in the kernel of $p$. `KPGenuineOrbitFamily`
requires that the chosen $\gamma_i\in E$ are good for $p$, their projections
belong to distinct conjugacy classes, and the projection of any compact set
meets only finitely many of those classes. Goodness means that if $p(x)$
commutes with $p(\gamma_i)$, then $x$ commutes with $\gamma_i$.

For $A$ finite abelian, $E$ a second countable locally compact Hausdorff
topological group, and a faithful coefficient character $\epsilon$ of $A$,
`KPGenuineOrbitFamily.eq_zero` extracts the individual coefficients from
$$
\sum_i c_i O_{\gamma_i}(f)=0
$$
for all compactly supported continuous $f:E\to\mathbb C$ with
$f(\kappa(a)x)=\epsilon(a)^{-1}f(x)$. Each $O_{\gamma_i}$ is `orbitalIntegral`
for a nonzero Borel measure on the quotient by the centralizer, whose
pushforward along the orbit map is assumed finite on compact sets.

The proof applies `HasSeparatingSets.eq_zero_of_maps` to the maps
$[x]\mapsto \kappa(a)x^{-1}\gamma_i x$ indexed by $(i,a)$. Their images are
disjoint. Projection detects $i$, and then goodness makes the two conjugates
equal, so injectivity detects $a$. Translation preserves finiteness on compact
sets. For an arbitrary compactly supported continuous test, `average` sums
its left translates with weights $\epsilon(a)$. Reindexing makes this an
anti-genuine test. For each test only finitely many pairs can contribute,
by the compact projection condition. Integrating the finite character sum
therefore gives a vanishing sum for all tests with coefficients
$c_i\epsilon(a)$. The term at $a=1$ gives the result.

This is a direct application of measure separation. A trace identity or a
passage from a smaller test space to continuous tests must be supplied separately.
