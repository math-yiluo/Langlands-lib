# Proof of the component comparison

`descentXi` first identifies `Input.FixedXi` with the fixed points in
the supplied quotient. The kernel condition says that two geometric
points have equal images exactly when they represent the same coset
of the identity component. Send a fixed coset to the image of a chosen
representative. Equivariance makes that image fixed and the coset
criterion gives injectivity. Conversely a lift of a fixed image gives
a coset fixed on every representative. The chamber comparison then
identifies these fixed points with the stabilizer of the normalized
pair, as in VII.5.8(4).

Let \(m\) be the order of the stabilizer. It is nonzero because the
stabilizer is finite and contains the identity. Under `D.model.Elliptic`
and `R.GoodLevel`, unfolding `D.auxiliary R` and `CentralizerModel.factor`
gives the positive power of \(m\). For \(b=\texttt{base}\ D\) we get

\[
  D.\mathrm{auxiliary}(R)=m b=m^2(m^{-1} b).
\]

For any nonzero vector in a complex module,
equality of the two scalar multiples implies \(m=m^{-1}\). Multiplication by \(m\) gives \(m^2=1\), hence \(m\) divides one in the
natural numbers. Thus the two distributions agree exactly when \(m=1\)
or \(b=0\). For equality on a single test \(f\), the same argument gives
\(m=1\) or \(b(f)=0\).

This compares the powers in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.3.2, p. 789 and VII.5.8,
pp. 828–830 with the remaining data held fixed.
