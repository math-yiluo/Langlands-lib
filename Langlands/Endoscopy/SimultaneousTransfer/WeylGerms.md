# Removing the nonelliptic part of a Fourier density

`LieFourier.OrbitDecomposition.Expansion.toGermExpansion` gives sufficient
conditions for [finite detection and elliptic density](GermExpansion.md).
The application is the approximation of a cuspidal germ by the Fourier
transform of a regular elliptic test in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. I, I.4.1, pp. 74–75, (2), as used
in I.4.12, p. 100. The disintegration and local expansion below are
additional hypotheses for this argument.

Use the vector space, Fourier transform, cuspidal tests and germ map $J$
of [LieFourier](LieFourier.md). Let $D$ be an open set on which all
supported tests are cuspidal. Write $\mu$ for the Fourier Haar measure.
`OrbitDecomposition` assumes a measure $\nu$ on an index space and a
measurable kernel $i\mapsto m_i$ with

$$\mu|_{D^c}=\int m_i\,d\nu(i).$$

In a Weyl formula the measures $m_i$ are carried to the vector space by
the orbit maps. Discriminants and multiplicities may be included in
$\nu$. For every cuspidal test $f$ assume
$\int w_i(x)f(x)\,dm_i(x)=0$ for almost every $i$, with prescribed
weights $w_i$.

`Represents` asks that $L(\widehat f)=\int d(x)f(x)\,d\mu(x)$ on cuspidal
tests for a locally integrable $d$, and that for almost every $i$ we have
$d=c_iw_i$ almost everywhere for $m_i$, for some scalar $c_i$.
The product $df$ is integrable by continuity and compact support of $f$.
Kernel integration now makes the integral over $D^c$ zero, since on
each of the indicated fibers the scalar factors out. This argument in
`mem_densities` needs no measurable choice of $c_i$.

Finally `Expansion` assumes finitely many forms $L_j$ with such densities,
a neighborhood $U$ of zero and vectors $e_j$ giving
$J(f)=\sum_j L_j(f)e_j$ for tests supported in $U$. Assume a contracting
scalar $s$ acts on the forms by a matrix under precomposition with
$f(x)\mapsto f(s^{-1}x)$. If all $L_j(f)$ vanish, the same holds after
every iterate of this dilation. Eventually the support lies in $U$, so
the dilated germ vanishes. Injectivity of the dilation on germs gives
$J(f)=0$. This proves detection for all cuspidal tests. Construction of
the Weyl measures, local expansion and Fourier densities for a given Lie
algebra remains a separate analytic problem.
