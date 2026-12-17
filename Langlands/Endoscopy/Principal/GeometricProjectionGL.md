# The projection test for the signed inverse transpose

For `Langlands.Endoscopy.glTwist` of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, arXiv:2410.13504v3, §1.4 p. 18, the abelian quotient in the
argument of E.5 pp. 201–202 can be tested with determinants.
The source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
These two point calculations are specializations of the reasoning behind
`GeometricQuotient.q_twisted_sc` and `GeometricQuotient.q_twisted`.

* `Langlands.Endoscopy.Principal.det_twisted_of_det_one` shows that
  $\det(x^{-1}\delta\theta(x))=\det(\delta)$ if $\det x=1$.
  The coefficient involution $\sigma$ preserves the unit determinant
  by `RingHom.map_det`, then `Shimura.KottwitzDual.det_twist` inverts it.
  Multiplicativity gives the result for any matrix size.
* `Langlands.Endoscopy.Principal.det_twisted_ne_of_sq_ne` tests the
  unrestricted assertion in split rank one. By `det_twistedConj_one`,
  the rank-one norm is $x_{00}^2$ for the identity coefficient action,
  so the determinant acquires its inverse $x_{00}^{-2}$. Cancelling the
  original determinant gives inequality whenever $x_{00}^2\ne1$.
  For instance $x_{00}=2$ works in characteristic zero.

The arguments use only a field extension with the indicated automorphism.
They test the image of the twisted coordinate and make no transfer assertion.
