# DiscreteSeriesCoefficientOrbitalStatement

`Langlands.RealReductive.DiscreteSeriesCoefficientOrbitalStatement` applies
to a linear real reductive group of inner type with Haar measure \(\mu\)
on \(^{0}G=\ker H_G\). The representation \(\pi\) is an irreducible
discrete series modulo \(A_G\), with split character \(\chi^{-1}\) and
central character \(\omega\). Its coefficient is
\(b(g)=d\langle x,\pi(g^{-1})x\rangle\) for a unit \(K\)-finite vector
\(x\) and its formal-degree normalization \(d\) for \(\mu\).

For regular \(\gamma\in{}^{0}G\), the function
\(x\mapsto b(x^{-1}\gamma x)\) descends to the left quotient by the
centralizer of \(\gamma\) in \(^{0}G\). It is integrable for every
quotient measure compatible with \(\mu\) and a Haar measure on the
centralizer, as in `OrbitalMeasureData μ γ`. Its integral is zero at
nonelliptic regular \(\gamma\).

On the regular elliptic set of \(^{0}G\), the integral over the group
itself
\[
 y\longmapsto \int_{{}^{0}G} b(x^{-1}y^{-1}x)\,d\mu(x)
\]
converges absolutely and defines a continuous function. The integrals
of the absolute values are bounded as \(y\) ranges over any compact
subset of that set. Here ellipticity means compactness of the
centralizer in \(^{0}G\). These are the three clauses of S13.3 of the real
reductive groups design note.

Harish-Chandra (1966), Theorems 5–6, p. 32, and Lemma 26, pp. 35–36,
give the absolute convergence bound and its local uniform and
continuity forms for the orbital integrals of Schwartz functions.
Over the elliptic set the compact centralizer permits the group
integral by quotient integration. Theorem 11, p. 78, gives nonelliptic
vanishing for \(K\)-finite, infinitesimal-centre-finite \(L^2\)
functions.
[Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966)](https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf).

Arthur (1976), formula (1), p. 205, states the discrete-series
coefficient application. Section 1, pp. 207–208, specifies the real
reductive class used in his extension, and the \(p=0\) case of the
proof in §9, p. 255, gives ordinary orbital vanishing in this setting.
[Arthur, *The characters of discrete series as orbital integrals* (1976)](https://www.claymath.org/library/cw/arthur/pdf/4.pdf).
