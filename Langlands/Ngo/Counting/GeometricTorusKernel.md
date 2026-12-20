# Kernel detection for geometric Picard twists

`GeometricTorusKernelStatement` expresses the cohomological step of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.6, printed
p. 144, in the geometric coordinates of Lemma 8.2.4. It applies to a
morphism of a torus into any affine group of finite type.

Let \(F\) be a nonarchimedean local field and \(K\) an algebraically
closed field. Identify the completed maximal unramified extension of
\(F\) with \(E=K((t))\) over \(F\), respecting the valuation rings, and
its integral disc with the power series disc compatibly with their
generic points. Suppose \(\tau\) on \(E\) corresponds to a lift of
geometric Frobenius under this identification.

For a torus \(T\) with smooth geometrically connected integral model
\(M\), every geometric framed twist is represented by a loop in
\(T(E)\). Denote this surjection by \(q\) and take the action \(s\) on
twists induced by \(\tau\). Use any completed point map and any comparison
\(a\) from local torus cohomology to the torsion coinvariants satisfying
`IsFrobeniusComparison` for the transported map \(q\). In particular the
comparison in `IdentifiesLocalH1` has this property after evaluation at
geometric Frobenius.

Let \(f:T\to G\) be a morphism as above. For \(c\in H^1(F,T)\) and
\(z\in T(E)\) such that \(q(z)\) represents \(a(c)\), the image of
\(c\) under `schemeH1Map` is neutral exactly when
\(f(z)=g^{-1}\tau(g)\) for some \(g\in G(E)\). Given a smooth
geometrically connected integral model \(N\) of \(G\), this also holds
exactly when \(g^{-1}f(z)\tau(g)\) belongs to \(N(\mathcal O_E)\) for
some \(g\in G(E)\). This last equation detects a fixed coset. Additional
conditions on a coset, such as the affine Springer condition, do not
enter the test.
