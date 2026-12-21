# Local and complementary factors of symmetric Hecke tests

Arthur, *The endoscopic classification of representations*, §3.5, Corollary 3.5.3, p. 163, tests (3.5.12) on compatible families whose distinguished member is a product $f_v f^v_1$. The same convention occurs in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, Proposition 4.3.9, p. 99, (4.3.31). This module isolates the function-space part of this prescription. It works inside the symmetric subspace of [Hecke](Hecke.md), with the same central character and one symmetry at each place. There is no integration or volume factor in the multiplication of functions.

Write $j_v$ for `ofPlace` and $W$ for `awayKernel F G {v}`, the subgroup of adelic points with identity component at $v$. For $z\in G(\mathbb A_F)$, `awayPart` is $j_v(z_v)^{-1}z\in W$. The map `multiplyAt` sends $(f,g)$ to
$$ z\longmapsto f(z_v) g(j_v(z_v)^{-1}z). $$

`localTests` is the complex span of $x\mapsto p(j_v(x)y)$ for symmetric adelic tests $p$ and $y\in W$. `awayTests` is the span of $y\mapsto q(j_v(x)y)$ for symmetric adelic tests $q$ and $x\in G(F_v)$. All fixed values are allowed, since both factors of a nonzero product may vanish at the identity. These are internal descriptions of the factors for the chosen global space, which need no decomposition of a joint smooth test into a finite sum of products.

`Splits` means that every pair of elements of these spans gives a symmetric Hecke test under `multiplyAt`. Given this condition `prodAt` returns the test with its membership proof. `PlaceTestsStatement` gives three facts.

1. To check `Splits` it suffices, and is necessary, to check products of two generating slices, possibly of different global tests.
2. If a product is a symmetric Hecke test and one factor is nonzero, the other belongs to its slice space. This holds without `Splits`.
3. Evaluation of `prodAt` at $j_v(x)y$ is $f(x)g(y)$.

Consequently, under `Splits`, the spaces capture exactly the nonzero pure products in the given symmetric Hecke space. The statement does not assert that arbitrary central or compact subgroup data split at $v$, or identify the slice spaces with independently constructed local spaces.
