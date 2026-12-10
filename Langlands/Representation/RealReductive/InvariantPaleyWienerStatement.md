# The invariant Paley–Wiener theorem

`Langlands.RealReductive.InvariantPaleyWienerStatement` states S10.3′.
The source is Clozel and Delorme, *Le théorème de Paley–Wiener invariant
pour les groupes de Lie réductifs. II* (1990), printed pp. 193–195,
especially the relation (★) on p. 194 and Théorème 1 on p. 195.
`R.IsConnectedRealPoints` expresses the scope \(G=\mathbf G(\mathbb R)\)
for an algebraically connected reductive group \(\mathbf G\). [Part II](https://www.numdam.org/articles/10.24033/asens.1602/)

Fix a minimal parabolic and the standard cuspidal parabolics that
contain it. A family assigns a value to each of their fine inducing
representations and each complex exponent. `ParabolicPair.IsFineBasicData`
is independent of the exponent, so it is evaluated at zero when forming
the inducing index. The test in the trace condition is smooth,
compactly supported, and bi-\(K\)-finite. Its support is in
\(K\exp(B_r(\mathfrak a_{\min}))K\), where \(r>0\). The trace uses
`ParabolicPair.normalizedInduction` and `HasTraceOn` for the whole
group, represented by the top subgroup with its Haar measure.

The four conditions on the family are as follows.

1. For a fixed parabolic, a finite set of inducing models represents all
   equivalence classes with a nonzero slice in the exponent.
2. Each slice in the exponent is the Fourier–Laplace transform of a
   smooth function supported in \(B_r(\mathfrak a_P)\), with kernel
   \(\exp(\nu(X))\). A finite basis determines the normalization of
   Lebesgue measure on \(\mathfrak a_P\). The symmetric bilinear form
   \(B\) is invariant under the adjoint action and the Cartan involution,
   positive definite on \(\mathfrak p\), and negative definite on
   \(\mathfrak k\). The ball uses \(B(X,X)\le r^2\) since the Cartan
   involution acts by \(-1\) on the split part. These conventions follow
   Part I (1984), §1.5–1.6, printed p. 431. [Part I](https://doi.org/10.1007/BF01388832)
3. If conjugation by \(k\in K\) transports the zero Levi, split torus,
   inducing representation and exponent to another datum, their values
   agree. With \(k=1\) this gives descent through changes of inducing
   model, and with \(P=Q\) it gives the Weyl-group invariance.
4. For \(P\subseteq Q\), the relative pair in the zero Levi \(M_Q\)
   realizes \(P\cap M_Q\) with split torus \(A_P\cap M_Q\) and nilradical
   \(N_P\cap M_Q\). Its zero Levi is identified with \(M_P\) by the
   inclusions into \(G\). A continuous complex-linear isomorphism
   intertwining its normalized induction at exponent zero with the
   finite product of the given representations of \(M_Q\) expresses the
   decomposition (★). This product carries the finite direct sum
   action. The linear isomorphism given by addition
   \(\mathfrak a_Q\oplus\operatorname{Lie}(A_P\cap M_Q)\to\mathfrak a_P\)
   identifies each exponent on \(Q\) with its extension by zero.
   The value of the family at that extension is the sum of its values on
   the constituents at the exponent on \(Q\), with multiplicities.
