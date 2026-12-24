# Globalizing Levi pairs at real and complex places

`Langlands.Stabilization.Local.ArchimedeanGlobalization.Statement`
concerns the field and cohomology steps at infinity in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1249–1253, for the proposition of X.7.4, pp. 1233–1234.

Let \(F\) be a number field with algebraic closure \(\Omega\), let
\(\varphi:F\to\mathbf C\) be an embedding, and let \(E/F\) be a
finite Galois subextension in \(\Omega\). There is a number field
\(B\) between \(F\) and \(\Omega\), with an embedding
\(\tau:B\to\mathbf C\) extending \(\varphi\) and real exactly when
\(\varphi\) is real. There is a finite Galois layer \(N/B\) in
\(\Omega\) containing \(E\). All embeddings of \(N\) are nonreal.
Its degree over \(B\) is two for real \(\varphi\) and one for nonreal
\(\varphi\). The construction can use a preliminary extension
containing a square root of \(-1\).

For every `WeilMapSystem` for \(B\) in \(\Omega\), take any local
Weil map \(j\) at \(\tau\) from \(W_{\mathbf R}\) in the real case
or \(W_{\mathbf C}\) in the complex case. Then `Extends` holds for
this map and the layer \(N\). The predicate has the following meaning.

* Use an action of \(\operatorname{Gal}(N/B)\) on the root datum
  commuting with the twist, with a Levi subset satisfying
  `LeviComparison.LeviAction`. The global action uses the projection
  at \(N\), and the local action uses its composite with \(j\).
* Suppose \(y\) is a local continuous two-term cocycle for the Levi
  complex over the central cocycle \(a_0\) in the sense of
  `LeviComparison.Over`. There are a global continuous cocycle \(z\)
  for the full complex and a central cocycle \(a\) whose class is
  the `CentralImage.Image` of the class of \(z\).
* The pullback of \(z\) along \(j\) projects to \(y\) as a pair, and
  \(a\circ j=a_0\) pointwise.

The formulation uses the central cocycle and two-term description of
the datum. Its geometric interpretation and the initial realization
of the twisted group are separate parts of X.7.4.
