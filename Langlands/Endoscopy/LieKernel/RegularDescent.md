# Lifting tests from a regular Cartan

Let $P$ be an [analytic kernel](Analysis.md) for a connected reductive group over a characteristic-zero nonarchimedean local field $F$. Fix a regular semisimple $Y$ and write $T=G_Y$ and $\mathfrak t=\mathfrak g_Y$. Let $U\subset\mathfrak t(F)$ be compact and open. Assume every point of $U$ is regular semisimple with stabilizer $T(F)$ and no two distinct points of $U$ are conjugate by $G(F)$. The point $Y$ need not lie in $U$.

`RegularDescentStatement` prescribes the normalized orbital integral on $U$. Given a complex function $\varphi$ on $\mathfrak t(F)$ locally constant at each point of $U$, there exists a locally constant compactly supported test $f$ on $\mathfrak g(F)$ whose closed support lies in the union $S$ of the rational orbits through $U$. For $Z\in U$ and $g\in G(F)$,
$$
J(\operatorname{Ad}(g)Z,f)=\varphi(Z),
\qquad J(V,f)=0\quad (V\notin S).
$$
For every regular semisimple $X$ one has the absolutely convergent formula
$$
J(X,\widehat f)=\int_U \widehat i(X,Z)\,\varphi(Z)\,dZ,
$$
where $dZ$ is the self-dual measure of the restricted pairing. The formula uses the same coherent orbital measures in $J$ and in the definition of $\widehat i$.

This formulation isolates the local construction in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §8.5 (1)–(2), pp. 200–201, and the integral computation in §8.8, p. 203, following (3). There $U=i(\omega)$ and the prescribed function is transported from a character on $\omega$. The disjointness in §8.4 (7)–(8), p. 200, separates the rational Weyl translates. Here the orbit condition gives the same disjointness and the prescribed function can vary over all locally constant functions on the patch. The conjugation map near a regular Cartan point gives local lifts, which can be combined by a finite partition of $U$ into compact open sets. In the expansion of §1.1, p. 154, each rational Weyl translate contributes the same integral, cancelling the inverse Weyl order. The integration domain here stays in the chosen Cartan, so there is no further change of variables by an embedding of a different torus.
