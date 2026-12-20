# The even orthogonal Whittaker datum in Levi coordinates

In the matrix model of the quasi-split special orthogonal group in
dimension \(2m+2\), let \(U\) be the upper unitriangular subgroup and set
\[
 \chi(u)=\psi\left(\sum_{i=0}^{m-1}u_{i,i+1}\right).
\]
Here \(F\) is a finite extension of \(\mathbb Q_p\), \(d\in F^\times\)
specifies the binary plane, and \(\psi\) is any additive character of
\(F\). Genericity requires a nontrivial character. The coordinate
identity makes sense without this assumption.

`EvenWhittakerRestrictionStatement` asserts three facts.

* `matrixReflection` transports conjugation by the rational reflection
  \(\epsilon\) through `Comparison.specialEquiv`. It preserves both
  \(U\) and \(\chi\). The reflection changes the sign of the trace-zero
  coordinate, which lies outside the entries used in the sum.
* In any `IsEvenBlockChart` for a flag without a wing or with last cut
  \(m\), the preimage of \(U\) is the product of the upper unitriangular
  subgroups in the GL blocks and the corresponding unipotent subgroup
  in the residual special orthogonal group. The pullback of \(\chi\)
  is the product of the GL `entrywiseCharacter` values times the
  residual character defined by the same formula. This is `IsBlockDatum`.
* For either choice \(r^2=d\), in any `IsEvenWingChart` the preimage is
  the product of the upper unitriangular subgroups of the GL blocks
  specified by `c.finish`. The character is the product of their
  `entrywiseCharacter` values. This is `IsWingDatum`.

The last formula uses the first binary basis vector in the original
matrix coordinates. It is the sum of the two isotropic basis vectors
`leftAxis` and `rightAxis`. Only the left one can contribute in a
positive row of the block action. Thus the last simple entry inside a
block extending onto the left axis occurs with coefficient one. A cut
just before that axis makes the corresponding entry zero.

These are the coordinate identities needed to use the inherited
Whittaker datum in AGIKMS, §1.8, p. 27, and the reflection in the
connected restriction of §D.2, pp. 181–182. The statement concerns
the unipotent subgroups and their characters. It does not assert a
normalization for an operator on a representation.
