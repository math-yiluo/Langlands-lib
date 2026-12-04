# Transposed supported classes with dualizing coefficients

Let \(\ell\) be prime and \(k\) a field of prime characteristic
different from \(\ell\). Let \(f:X\to Y\) be a \(k\)-morphism of
separated finite-type \(k\)-schemes. Work with bounded constructible
complexes with \(\overline{\mathbf Q}_{\ell}\) coefficients, represented in
Lean by `Profinite.padicAlgClRingObj ℓ`. For a scheme \(T\) over \(k\),
write \(\mathbf 1_T\) for the tensor unit and \(\omega_T\) for the
exceptional pullback of the base unit by the structure morphism.
A Borel–Moore section is a morphism \(\mathbf 1_T\to\omega_T\).

For \(f:X\to Y\), exceptional adjunction identifies
\(\mathbf 1_X\to Rf^!C\) with \(Rf_!\mathbf 1_X\to C\).
When \(C=\omega_Y\), composition of exceptional inverse images gives
\(Rf^!\omega_Y\simeq\omega_X\). A supported class with dualizing
coefficients can therefore be read as a Borel–Moore section of \(X\).
The two conversions are inverse by the adjunction equivalence and
the isomorphism of dualizing complexes.
