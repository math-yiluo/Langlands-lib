# Spherical convolution on the adelic trace of a part

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 138–140, (3.3.2)–(3.3.3), uses the eigenvalue of a spherical test outside a finite set $V$ to separate contributions. `HeckeConvolutionStatement` gives this eigenvalue equation for the trace of a part of an adelic spectrum, indexed by an infinitesimal character $\nu$ and an outside character $c$. It assumes that the Hecke tests can be regarded as adelic tests with the same underlying functions. For any test $f$ at level $V$ and any spherical test $h$ outside $V$, it asserts the existence of a test $g=h*f$ at this level, with
$$
 \operatorname{tr}(d_{\nu,c},g)=\widehat h(p)\operatorname{tr}(d_{\nu,c},f)
$$
for every family $p$ realizing $c$ in the sense of `AdelicLevels.Realizes`. This is a derived statement. It leaves the existence of a realizing family open. The coefficient family $d$ is arbitrary and the traces use the library's iterated sums.

## Preserving the level

The convention for a double coset $K_v a K_v$ uses representatives $z$ of the cosets $z K_v$ and assigns volume one to $K_v$. Each summand evaluates $f$ at $z^{-1}x$ with $z$ inserted at the one finite place. `finite_translate` verifies that a finite translation stays in the Hecke space. It translates the support bound, keeps the coefficient space at infinity by commutation of the two adelic factors, and intersects the old finite level with a conjugate for the left invariance. `fixed_sum` reindexes the sum under left multiplication by a level element using the inverse permutation from its inverse. In `basis_mem` the local transversal is first inserted into the outside group by `transversal_ofPlace`. Twisted right invariance persists term by term.

## The eigenvalue

`left_fixed` and `HeckeBiInvariant.fixed_integrated` give fixed vectors under the outside compact. `spherical_of_away` compares the cosets defining the level Hecke operator with the chosen transversal. It matches representatives by equality in the quotient, which is enough for equality on a fixed vector. This argument works on an algebraic representation space.

`basis_integrated` computes the integrated operator for the translated sum by testing against the continuous dual and applying left invariance of Haar measure. The fixed-vector calculation and the single-place equation for $p$ now give scalar multiplication by the local value. Composing with the twisting operator and taking the finite-rank trace proves `basis_character`. `word` iterates this formula, and `character` uses linearity to treat the finite linear combination of products defining $h$.

To pass to the part at $(\nu,c)$, `HeckeBiInvariant.trace_part` expresses its trace as a single sum of the individual character values with the restricted coefficients. Only constituents with spherical label $c$ have nonzero restricted coefficient, so the same scalar factors out of the sum.
