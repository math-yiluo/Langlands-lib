# Rationality of conjugation on the full torus centralizer

`conjugateDescent` proves `ConjugateDescentStatement` by descent of affine coordinates. This supplies the algebraic step in comparing principal stabilizers for the adelic regrouping of Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.9, p. 224.

Over any test algebra the points fixing \(X\) commute, since they lift through the immersion of the torus centralizer. Suppose conjugators \(g\) over \(A\) and \(h\) over \(B\) both carry \(X\) to \(Y\). After mapping to a common algebra, \(h^{-1}g\) fixes \(X\). It commutes with the image of every rational point \(z\) fixing \(X\), so the conjugates of \(z\) agree there. Naturality of the adjoint representation justifies changing the algebra in this argument.

Use \(g\) twice, with the two maps into \(A\otimes_k A\). Every coordinate of \(g z_A g^{-1}\) belongs to their equalizer. As \(A\) is nonzero over the field \(k\), coefficient descent puts all those coordinates in the image of \(k\). Descent of affine points gives a rational \(w\) with this conjugate as its image. Injectivity of scalar extension on Lie vectors shows that \(w\) fixes \(Y\).

For a general \(h\), compare the conjugates in \(A\otimes_k B\). Flatness over the field makes the right inclusion injective, hence the desired agreement holds in \(G(B)\). Uniqueness follows by testing at \(A\) with \(g\) and using injectivity on points.
