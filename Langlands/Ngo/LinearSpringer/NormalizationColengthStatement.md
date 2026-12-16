# Serre's δ invariant as a length over the disc

`NormalizationColengthStatement` takes a field `k` and a monic polynomial `P` over `k[[t]]` of
positive degree whose image over `k((t))` is separable. Let `B = k[[t]][x]/(P)` be the spectral
order and `B♭` its normalization (`normalization P`, the integral closure of `k[[t]]` in `E`).
The statement says:

- the quotient `B♭/B` (`normalizationQuotient P hP`) has finite length as a `k[[t]]`-module;
- this length equals `delta P hP`, the dimension of `B♭/B` over `k`.

So Serre's invariant `δ = dim_k(B♭/B)` is also the colength of `B` in `B♭` over the disc. This
is the length form of "dimension as length" in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), §3.6.3, p. 46, where `δ_v(a) = dim_k(B♭/B)`. For `GL_r` the
Lie algebras of the unit group schemes of `B` and `B♭` are `B` and `B♭`, so this length is the
colength of the Lie algebra map of `J → J♭` that the dimension formula of §3.8 measures. That
identification of Lie algebras is not part of this statement.

Ngô works over an algebraically closed field. Here `k` is any field. The hypotheses (monic,
positive degree, separable generic fibre) are those of `SpectralOrderStatement` and
`SpectralNormalizationStatement`. They make `B♭` finite over `k[[t]]` and `B♭/B` a torsion module.
