# Induction from a conjugacy class on a smaller Levi height domain

For ordinary induction in Arthur, *A stable trace formula I*, §1 (1.7)
and §2 pp. 30–34, the height domain on the Levi can be smaller than the
intersection of the Levi with the height domain on the ambient group.
`ParabolicOrbitalMeasureStatement` formulates the measure comparison for
these two domains in topological group terms. It treats the unweighted
integral used when the modular factor is one on the class.

Let $G$ and $L$ be locally compact second countable Hausdorff groups.
Assume the hypotheses of `ParabolicConjugacyMeasureStatement` on the closed
semidirect product $P=M U$, the compact factorization $G=P K$, unimodularity
and Haar measures. Let $j:L\to M$ be a closed embedding of groups such that
every conjugation by an element of $M$ on the image agrees with conjugation
by some element of $j(L)$. For instance this holds if $M=j(L) Z(M)$.

Fix $x\in L$ and an invariant nonzero regular measure $q$ on
$L_x\backslash L$. Assume its image under the orbit map is finite on compact
sets in $L$. The measure $\rho$ induced on $G$ from this image pushed forward
by $j$ is finite on compact sets and invariant under conjugation. A finite
union of $G$-conjugacy classes carries $\rho$ if and only if it contains
$j(x)u$ for almost every $u$ with respect to the chosen Haar measure on $U$.
For $f:G\to\mathbb C$ integrable against $\rho$ we have

$$
 \int_G f\,d\rho = \int_{L_x\backslash L}\int_U\int_K
 f(k^{-1}j(l^{-1}xl)uk)\,dk\,du\,dq(l).
$$

This comparison uses the given Haar measures without imposing a normalization
on $K$. Local finiteness of the original orbital integral is a hypothesis.
