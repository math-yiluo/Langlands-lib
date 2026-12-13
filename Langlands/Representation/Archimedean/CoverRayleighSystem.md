# The Rayleigh system of a covering representation

For an irreducible unitary Hilbert representation of a finite central
cover, `coverRayleighOp` is \(U(X)=i\,d\pi(X)\) on compact-finite smooth
vectors in the covering exponential charts. Given a real Lie basis \(Y\),
`coverRayleighSystem` uses these operators on the underlying real domain
with its inclusion \(j\) into the Hilbert space, equipped with the real
part of the complex inner product. `coverRayleighLaplacian` realizes the
sum of squares as a complex linear operator.

The transfer identity `coverMatrixCoefficient_lie_eq_neg` applied in the
inverse adjoint direction gives
\[
\langle jU(X)u,\pi(g)jv\rangle
=\langle ju,\pi(g)jU(\operatorname{Ad}(p(g)^{-1})X)v\rangle.
\]
Conjugating the scalar \(i\) in the first argument cancels the minus
sign. At the identity this gives symmetry. For an adapted basis,
`repr_eq_lieTraceForm` gives the expansion of \(U(X)\) in the basis
operators. Unitarity then identifies the sum of squared norms of the
translated derivatives with `translatedRayleighEnergy`.

`hasWeakRayleighTranslates_of_pairing` takes a complex linear test \(J\)
and endomorphism \(T\). Suppose for each \(g,v\) there is a vector \(F\)
with \(\|F\|^2\le C_g\|Jv\|^2\) and
\(\langle jTu,\pi(g)jv\rangle=\langle Ju,F\rangle\) for all \(u\).
Lift each base group element by surjectivity of the cover. The transfer
identity and this pairing, after taking real parts, give the two weak
identities. The computed energy and the assumed test bound supply
`HasWeakRayleighTranslates`.
