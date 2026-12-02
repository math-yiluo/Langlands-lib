# Double cosets of the decomposition group above a closed point

Module `Langlands.Correspondence.Laumon.CoverPlaceDoubleCosetProof`, namespace
`Langlands.Henniart.Laumon`.

The theorem `coverPlaceDoubleCoset` proves `CoverPlaceDoubleCosetStatement`.
It yields a representative for each point above \(x\) that carries its
prescribed completion valuation ring to the valuation ring at \(x\), using
the given identification of the separable closures.

Write \(v_x\) and \(v_y\) for the valuations of the chosen completion data.
For \(y\) above \(x\), the restriction of \(v_y\) to \(K(Y)\) is centered at
\(y\), and its further restriction to \(K(X)\) is centered at \(x\).
Transport \(v_y\) along \(\tau^{-1}\) and apply
`PointCompletionChoice.exists_algEquiv_of_valuationCenter` at \(x\).
It gives \(s_y\) for which \(v_x\circ s_y\circ\tau\) has the valuation ring of
\(v_y\). Points away from the fiber may be assigned the identity.

For any \(g\) in the absolute Galois group of \(K(X)\), consider
\(w = v_x\circ g\circ\tau\). Its restriction to \(K(X)\) is that of \(v_x\),
since \(g\) fixes \(K(X)\) and \(\tau\) respects its two embeddings.
`existsUnique_valuationCenter_over` therefore gives a unique point \(y\)
above \(x\) where \(w|_{K(Y)}\) is centered. Finiteness of the morphism ensures
that \(y\) is closed. Conjugacy at \(y\) gives \(h\) over \(K(Y)\) such that
\(w\) has the valuation ring of \(v_y\circ h\). If \(t=s_y(\tau h\tau^{-1})\),
then \(v_x\circ g\) and \(v_x\circ t\) have the same valuation ring. Evaluating
at \(t^{-1}(a)\) shows that \(gt^{-1}\) preserves the valuation ring of \(v_x\).
`PlaceCompletionDatum.mem_stabilizer_iff` gives that it fixes the place, so it
fixes the decomposition field pointwise and lifts to an automorphism \(d\)
over that field. This gives the prescribed factorization of \(g\).

Conversely, an automorphism over the decomposition field preserves \(v_x\)
by the completion datum's intertwining identity and invariance of the
valuation on the local separable closure. In any proposed factorization at
\(y'\), the right factor fixes \(K(Y)\) after transport back along \(\tau\).
Consequently \(w|_{K(Y)}\) has the valuation ring of \(v_{y'}|_{K(Y)}\).
The unique center is \(y'\), which proves that \(y'=y\).

The sources are Serre, *Local Fields* (`serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`),
I §7, Proposition 19, printed p. 20, for Galois transitivity, and II §3,
Theorem 1 and Corollary 1, printed pp. 30–31, for places in finite separable
extensions. The proof uses transitivity through the completion choice
conjugacy theorem and obtains the geometric centers directly on affine
neighborhoods.
