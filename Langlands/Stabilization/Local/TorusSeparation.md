# Separating the ambient twists on an inducing torus

`TorusSeparation.Statement` is an analytic step for the last argument
of Mœglin–Waldspurger II, X.3.4, pp. 1162–1163, corollary (ii). The
argument compares integration over the ambient imaginary twists with
integration over the full imaginary twists of a proper Levi. The
polynomials below implement this distinction on one inducing torus.

Take `WeightedPadic.InducedOrbit` over an ambient lattice \(\Lambda\)
in a real vector space. Write \(\Gamma\) for its full inducing lattice,
\(q:\Gamma\to\Lambda\) for the projection, and \(p\) for the map of
imaginary tori satisfying \(e_y(p(s))=e_{q y}(s)\). Here
\(e_y(t)=\exp(i\,t(y))\), with periods in \(2\pi\mathbb Z\).
The measure \(\sigma\) on the inducing torus is additive Haar probability.
The argument concerns the lattice coordinates alone and makes no
assumption on the values of the inducing family.

For finitely many shifts \(u_j\), indexed by \(J\), choose nonzero
\(y_j\in\ker q\). Set \(z_j(t)=e_{y_j}(t-u_j)\) and

\[
 P_n(t)=\prod_{j\in J}\left(1-\frac{1}{n+1}
                   \sum_{k=0}^n z_j(t)^k\right).
\]

Each level set \(z_j=1\) has measure zero. Each \(P_n\) belongs to the
linear span of the lattice characters, vanishes on every \(u_j+p(s)\),
and has absolute value at most \(2^{|J|}\). Any change of variable which
permutes the indicated shifted characters preserves it. Almost everywhere
\(P_n\to1\), and for every complex \(g\in L^1(\sigma)\),
\(\int P_n g\,d\sigma\to\int g\,d\sigma\).

This gives explicit multipliers for the two kinds of integration. Their
realization on tests, the trace expansions and the existence of the
nonzero kernel vectors in a particular application are separate inputs.
