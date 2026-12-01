# Compact data supported on a finite double coset

Write \(Q\) for the finite integral parabolic and \(w_f\) for the finite Weyl representative. On a compact argument whose finite component has the form \(q w_f j\) with \(q\in Q\), \(j\in J\), `cutoffDatum` uses the compact Levi average of the cusp-product datum translated by the two finite Levi blocks of \(q\). It vanishes elsewhere. Two choices of \(q\) differ by an element of \(Q\cap w_fJw_f^{-1}\). `IsCutoffLevel` imposes that the Levi projections of this intersection fix the two inducing vectors, which makes the value independent of the choice.

`cutoffDatum_mul` combines this rule with compact Levi covariance under a compact parabolic element. `cutoffDatum_mul_ofFinite` gives right \(J\)-invariance and `cutoffDatum_mul_ofInfinite` identifies archimedean right translation with translation of the scalar datum. `cutoffDatum_expand` and `cutoffDatum_smooth` use the finite expansion of the compact average and its smooth extension.

The cut-off datum is derived for the Library's adelic lift of archimedean data. The lift takes the place of the factorization into local Whittaker functions in Shahidi, *On certain L-functions* (1981), proof of Theorem 5.1, pp. 351–352 (PDF pp. 56–57). Its support and covariance allow evaluation at \(w_f\) using the original finite inducing vectors.
