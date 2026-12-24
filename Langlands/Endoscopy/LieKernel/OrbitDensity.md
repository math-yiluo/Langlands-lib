# Fourier transform of one regular orbital integral

Fix a connected reductive group $G$ over a nonarchimedean local field $F$ of characteristic zero, a unitary additive character, and [kernel data](Comparison.md) $P$ whose group and centralizer measures are coherent ([`CoherentMeasures`](Analysis.md)). Use the positive-sign Fourier transform $f\mapsto\widehat f$ of $P$ and the ambient self-dual measure $dZ$. For regular semisimple $X$ the normalized orbital integral is $J_G(X,f)=|D^G(X)|_F^{1/2}\int_{G/T_X} f(\mathrm{Ad}(g)X)\,d\dot g$, with the centralizer and quotient measures of $P$ (`Kernel.J`).

`OrbitDensityStatement` asserts: for every regular semisimple $X$ there is a function $\theta_X$ on the Lie algebra $\mathfrak g(F)$ such that

- $\theta_X(Z)=0$ when $Z$ is not regular semisimple;
- $\theta_X$ is locally constant at every regular semisimple point;
- $\theta_X(\mathrm{Ad}(g)Z)=\theta_X(Z)$ for every rational point $g$ of $G$;
- for every Schwartz–Bruhat test $f$ the product $f\theta_X$ is absolutely integrable and
  $$J_G(X,\widehat f)=\int_{\mathfrak g(F)} f(Z)\,\theta_X(Z)\,dZ ;$$
- for every compact set $L\subseteq\mathfrak g(F)$ there are $c>0$ and an integer $n\ge 0$ with
  $$|D^G(Z)|_F^{1/2}\,|\theta_X(Z)|\le c\,\max\bigl(1,-\log|D^G(Z)|_F\bigr)^n$$
  for all regular semisimple $Z\in L$.

Here $|D^G(Z)|_F^{1/2}$ is `lieDiscriminantFactor F Z` and $|\cdot|_F$ is the normalized absolute value `LocalField.residueNormalizedAbsoluteValue F`. Thus the Fourier transform of the single orbital integral $J_G(X,\cdot)$ is a $G$-invariant distribution of the form $f\mapsto\int f\,e\,|D^G|_F^{-1/2}\,dZ$ with $e$ in Waldspurger's space $\mathcal E^G$.

## Sources

- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, notes by S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999: Theorem 4.4 (Theorem 3), stated on printed p. 2, for the invariant distribution $T=J_G(X,\cdot)$, which is supported on the closed orbit of $X$. Parts (1) and (2) give a locally summable density $F$ of $\widehat T$, locally constant on the regular set, and part (3) says that $|D^G|^{1/2}F$ is locally bounded, a stronger bound than the one stated here. The proof of parts (1) and (2) on printed pp. 30–31 reduces them to the case of a regular orbit, Theorem 1.1. Invariance of $B$ and of $T$ makes $\widehat T$ invariant, so the locally constant representative on the regular set is invariant.
- J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques*, J. reine angew. Math. 465 (1995), V.6, pp. 64–65: the space $\mathcal E^G$ of locally constant functions $e$ on the regular set with $|e(Z)|\le c\sup(1,-\log|D^G(Z)|_F)^N$ on each compact open set, and the distributions $f\mapsto\int f\,e\,|D^G|_F^{-1/2}\,dZ$ they define.

The value zero off the regular locus is a normalization: the regular locus is open and its complement has measure zero.
