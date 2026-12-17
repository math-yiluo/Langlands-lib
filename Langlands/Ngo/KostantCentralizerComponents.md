# The centre map on the Kostant section

`KostantCentralizerComponentsStatement` specializes the regular centralizer
results to the group \(J\) over the characteristic base \(\mathfrak c\).
Its source is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §2.3, Proposition 2.3.1 and Corollaire
2.3.2, p. 32. The formulation includes the comparison of the maps using
the definition of \(J\) as the pullback along the Kostant section.

Let \(G\) be split pinned over \(k\) with `GoodCharacteristic k p.base`.
Take an action representing the adjoint action, a characteristic map and
a Kostant section \(\epsilon\) for it. Given a representative
\(z:Z\to G\) of the scheme-theoretic centre, the canonical map
\(f:Z_{\mathfrak c}\to J\) composes with the inclusion of \(J\) to give
the base change of \(z\). For every \(a:T\to\mathfrak c\), the pullback
of \(f\) agrees with the centre map to the stabilizer of
\(\epsilon\circ a\) via the two canonical pullback isomorphisms.

For every algebraically closed field extension \(K/k\) and
\(a\in\mathfrak c(K)\), both maps induce surjections on connected
components. If \(Z\) is connected then both the stabilizer of
\(\epsilon(a)\) and the geometric fibre \(J_a\) are connected. The
statement imposes no additional regularity condition on \(a\).
