# Normalized regular orbital integrals

Let $G$ be connected reductive over a nonarchimedean local field of characteristic zero. Give the group a Haar measure and the regular centralizers a coherent system of Haar measures. Use the corresponding quotient measures in the [normalized orbital integral](Comparison.md) $J_G(X,f)$. It includes the factor $|D^G(X)|_F^{1/2}$.

`OrbitalsStatement` asserts absolute convergence for every regular semisimple $X$ and every Schwartz–Bruhat test $f$. For fixed $f$, the function $X\mapsto J_G(X,f)$ is invariant under rational conjugation, locally constant at each regular semisimple point and bounded uniformly over those points. Its zero extension to each Cartan indexed by a regular semisimple point has compact support in the whole Cartan. This allows the support to meet the singular locus.

The pairing and additive character are parameters of `Kernel`. None of these assertions uses its Fourier coefficients.

The source is J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), III.1, pp. 48–49, III.3(b,c), p. 49 and the end of III.6, p. 52, in the case $M=G$. The last reference uses Harish-Chandra's boundedness theorem for ordinary normalized orbital integrals. Coherence allows changes of centralizer measure by a positive constant on each rational conjugacy class of tori. Finiteness of the classes allows one bound for the resulting integrals.
