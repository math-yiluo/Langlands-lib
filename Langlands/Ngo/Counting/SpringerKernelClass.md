# The kernel class on geometric affine Springer points

`SpringerKernelClassStatement` expresses the class construction in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.6 and the
following decomposition, pp. 144–145, using the geometric affine Springer
fibre of §3.2. It applies to an action with the following data.

* Fix a nonarchimedean local field \(F\), integral Laurent coordinates
  \(E=K((t))\) on the completed maximal unramified extension with \(K\)
  algebraically closed, a compatible disc identification and the transported
  geometric Frobenius \(\tau\).
* Take a closed immersion \(f:T\hookrightarrow G\) of a torus into an affine
  group of finite type over \(F\), with smooth geometrically connected
  integral models \(M,N\). For the geometric twists \(P\) of \(M\), the
  completed point map, action \(s\) on twists and comparison
  \(a:H^1(F,T)\simeq (P_s)_{\rm tors}\) satisfy the compatibility conditions
  `IsCompletedPointMap`, `ActsOnGeometricTwists` and `IsFrobeniusComparison`.
* On the power series disc use the two pulled back models, a Springer
  datum for the ambient model and a centralizer family for the torus model.
  Both the space acted on and the target of the invariant map are separated
  over the disc. The family at the reference section induces \(f_E\) under
  the specified generic identifications. Assume that whenever the inverse
  translate of the reference section by \(g\in G(E)\) extends to the disc,
  so does the inverse translate by \(\tau(g)\).

For the resulting action of \(P\) on geometric Springer points \(X\), there
is an injection \(D:X\to G(E)/N(\mathcal O_E)\) intertwining loop twists
with left multiplication by their images under \(f\). A point maps to the
coset of \(g\) precisely when its Grassmannian point is the framed class of
the loop of \(g\). The coset occurs precisely under the extension condition
above. The induced Frobenius permutation is unique, equivariant over \(s\)
and pointwise periodic. Stabilizers in \(P\) are torsion.

For each twisted object \((m,p)\), the integral relation
\(g^{-1} f(z)\tau(g)\in N(\mathcal O_E)\) holds for any representatives of
\(m,p\). Its class lies in the kernel of \(H^1(F,T)\to H^1(F,G)\), is
constant along arrows and corresponds via \(a\) to the class of \(p\).
The fibres are given by Frobenius conjugacy of the twists.
