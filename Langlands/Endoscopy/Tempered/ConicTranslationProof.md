# Translation of the inverse Fourier test

`Langlands.Endoscopy.Tempered.conicTranslation` proves
`ConicTranslationStatement`. Write \(T\) for `pairingFourierSB`,
\(L=M^\perp\) for the annihilator under the pairing character
\(E(y,x)=\psi(\beta(y,x))\), and \(f=1_{x+M}\). Take
\[
 A=-a_n,\qquad \phi(y)=Tf(A^{-1}y),
\]
that is, \(\phi\) is `scalarDilation A (T f)`.

**The inverse Fourier test.** By `pairingFourierSB_scalarDilation`, the
second transform \(T\phi\) introduces the Haar modulus of \(A\) raised to
\(\dim_F Y\). Fourier inversion for the self-dual pairing
(`exists_pos_bicharacterFourier_bicharacterFourier`) introduces a positive
measure constant and evaluates \(f\) at \(-Ay=a_n y\). Both factors are
nonzero, so \(T\phi=c\cdot f(a_n\,\cdot)\) with \(c\ne0\), which is the
required multiple of `scalarDilation (a n)⁻¹ f`. In the other direction,
`pairingFourierSB_latticeCosetTest_apply` gives
\[
 \phi(y)=1_L(A^{-1}y)\, E(A^{-1}y,x)\,dY(M).
\]

**Choice of the threshold.** The annihilator \(L\) is a compact open
subgroup. Take the compact set of centers \(K\) and the scalar
neighborhood \(V\) from `conicSeparation`. Apply `MixedChart` with the
compact set of directions \(L\) and the error neighborhood
\(L\cap K^\perp\) of zero; it returns a neighborhood \(D\) of the
identity and a scalar neighborhood \(B\). A private tube-lemma argument
shows that scalars near zero carry a fixed compact set into a given
neighborhood of zero. Applied to \(L\) and the neighborhood
\(e.\mathrm{source}\cap e^{-1}(D)\) of zero, it shows that for large \(n\)
the set \(A L\) lies in the source and \(e(AL)\subseteq D\). Applied to
the compact set \(\{0\}\cup\{p^m:m\ge0\}\) of \(F\) and to \(V\cap B\), it
shows that for large \(n\) every \(s=A p^m\), \(m\ge0\), lies in \(V\cap B\).

**Transport.** The support of \(\phi\) lies in \(AL\), hence in the source
of \(e\). `GermDilation.transport` gives \(b\) with `InChart e φ b`. Since
\(b(e(y))=\phi(y)\) on the source and the support of \(\phi\) maps into
\(D\), \(b\) vanishes outside \(D\).

**The right translation identity.** Choose \(m\) by separation, so that
\(t=p^m\) satisfies \(t x\in K\) and \(t L\subseteq L\). Given \(g\), take
\(z\in L\) with \(w=g^{-1}(s z)\in W\) and \(r=E(z,t x)\ne1\).
Equivariance of \(e\) gives \(e(s z)=g\, e(w)\,g^{-1}\), since \(w\in W\)
lies in the source and so does \(g w=s z\). If either \(j\) or
\(j\,e(s z)\) belongs to \(D\), both are in the target and the coordinate
change is \(e^{-1}(j\,e(sz))=e^{-1}(j)+s z+s u\) for some
\(u\in L\cap K^\perp\). After division by \(A\) this adds
\(t z+t u\in L\) to \(A^{-1}e^{-1}(j)\), which preserves membership in
\(L\). Bilinearity turns the phase factor into
\(E(z,t x)\,E(u,t x)\), and \(E(u,t x)=1\) by symmetry of \(E\), since
\(u\in K^\perp\) and \(t x\in K\). Hence
\(b(j\,e(sz))=r\,b(j)\). Outside this case both values of \(b\) vanish.
This proves the right translation identity for every \(j\).
