# Prescribing quadratic norm classes from rational parity

For a number field \(L\), a commutative \(\mathbb Q\)-algebra \(R\) and a
rational number \(d\), `IsRationalTensorNorm` asks whether the image of
\(d\) is the determinant norm of a unit in \(R\otimes_{\mathbb Q}L\).
Naturality of the determinant makes this predicate covariant under maps
of rational algebras.

Suppose \(L/\mathbb Q\) and \(S/T\) are quadratic extensions of number
fields with \(L\subseteq S\). Let \(\sigma\) be an involution of \(S\)
fixing \(T\) and moving some element of \(L\). For a family of units
\(u_v\in T^\times\) equal to one outside a finite set of rational places,
assume that evenly many places in the set fail the above test for
\(d_v=N_{T/\mathbb Q}(u_v)\) and \(R=\mathbb Q_v\). Then
`exists_prescribed_of_even` supplies \(x\in T^\times\) such that at every
place, even after further scalar extension to a commutative algebra \(F\)
via a rational algebra homomorphism from the completion, one has
\[
  1\otimes u_v=(1\otimes x)\sigma_F(z)z,\qquad
  z\in(F\otimes_{\mathbb Q}S)^\times.
\]

Indeed, the restriction map on the two quadratic Galois groups has trivial
kernel because the nonidentity automorphism of \(S/T\) acts nontrivially
on \(L\). By `exists_scalar_tensorNorm_of_even` a common rational scalar
makes the images of the \(d_v\) local norms from \(L\). These images
before scaling are the determinant norms of \(1\otimes u_v\) by base
change. Thus `prescribedTensorNormClasses` applies. The quadratic factor
calculation `exists_norm_factor` expresses the resulting equation as
\(1\otimes x=(1\otimes u_v)q\sigma(q)\). Taking the image of \(q^{-1}\)
under scalar extension gives the required witness.

This is a derived arithmetic form of the passage from vanishing product
to a global difference in R. Kottwitz, *Points on some Shimura varieties
over finite fields*, JAMS 5 (1992), proof of Lemma 18.1, printed
pp. 439–440, especially p. 440.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
