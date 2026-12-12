# Virtual Frobenius and a central genuine Frobenius power

`AbelianScheme.HasCentralGenuinePowerFactor` records a positive
power of a prime-local endomorphism as a genuine Frobenius power
followed by a prime-local automorphism of the base-changed finite
model. It requires the genuine Frobenius power to be central in
the rational endomorphism algebra over the extension field.

For a finite model of cardinality \(p^a\), choose a positive power
\(s\) for which genuine Frobenius is central. If relative Frobenius
has exponent \(m\), take the virtual power \(as\) and genuine
power \(sm\). Their absolute Frobenius exponents agree, and the
genuine power is central because it is a power of the chosen
central element.

`exists_virtualFrobeniusP_finiteModel` obtains this comparison for a
virtual abelian scheme over an algebraic extension of a finite
field. It descends the underlying abelian scheme and transports
the prime-local twist identification to the base change of the
finite model. Naturality of relative Frobenius identifies the
transported virtual Frobenius with the conjugated endomorphism.

The comparison supplies the genuine Frobenius and the prime-local
automorphism used in Kottwitz, *Points on some Shimura varieties
over finite fields*, §10, Lemmas 10.6–10.7, pp. 405–406.
[Published article](https://doi.org/10.2307/2152772)
