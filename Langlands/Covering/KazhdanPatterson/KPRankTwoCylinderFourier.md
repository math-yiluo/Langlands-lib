# Translation of Fourier coefficients in split coordinates

For a compact abelian group $G$ with Haar measure $\mu$, the map
`splitCylinderFourierMap` evaluates the mixed Fourier transform of a
continuous compactly supported test on $\mathbb R\times G$ at a compact
character $\chi$ and real frequency $s$. The compact coefficients depend
linearly on the test by integration over $G$. Their continuity and compact
support in height give integrability for additivity of the real transform.
Scalar multiplication passes through both integrals.

`splitCylinderTranslate` sends $f(t,x)$ to $f(t+r,ax)$. Translation on
the argument gives the multiplier `splitCylinderPhase`
$$
  \chi(a)\exp(2\pi i r s).
$$
Indeed `splitCompactCoeff_translate` gives the first factor and
`VectorFourier.fourierIntegral_comp_add_right` gives the second. The
positive sign follows from changing variables in the transform with
negative phase. Composing translations multiplies the two phases. In
particular opposite height shifts cancel in the determinant multiplier.
