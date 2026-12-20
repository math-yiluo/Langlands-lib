# The genuine discrete contribution to a covering period

Fix a rank-two cover with parameter zero, a quotient realization
`CoverPeriodModel` with volume \(\tau\) and unitary \(U\), and let \(P\) be the
orthogonal projection onto `jointCoverBase`, the genuine discrete subspace.
`CoverPeriodModel.Factorization` records a product \(L=ST^*\), continuous
rows \(k,m\) for the two factors in this model, and commutation of \(P\) with
\(T^*\). With a finite automorphic measure, `factorization_of_convolution`
constructs this data from a given product of compactly supported continuous
convolutions, the second taken with adjoint. The rows come from
`CoverPeriodModel.diagonal`. The projection commutes with right translations
by `jointCoverBase_map` and `starProjection_map_comm`. Integrating and taking
adjoints gives the required commutation.

For an ordinary cutoff \(B\) write \(D=p^{-1}B\) for its preimage under
`periodProjection`. `Factorization.remainder` is the integral
\[
 J(B)=\int_D \langle (1-P)k(x),(1-P)m(x)\rangle\,d\tau(x).
\]
This definition uses the full orthogonal complement of the genuine discrete
subspace. It makes no spectral assertion about that complement.

Suppose the Haar measure satisfies `ProjectionMeasure`, \(L\) acts by
convolution against a continuous compactly supported test \(f\), and
\(LP\) is trace class. For a compact measurable \(B\), `Factorization.split`
proves
\[
 \operatorname{coveringPeriod}(f,B)-J(B)
    =\operatorname{tr}(1_D U^{-1} LP U).
\]
Properness gives compactness of \(D\), and separability follows from the
second countable quotient with regular measure. `HasPeriodRows.diagonal`
and `CoverPeriodModel.integral` reduce the period to the full row integral,
which `HasPeriodRows.split` decomposes. If the ordinary omitted measure tends
to zero then so does \(\tau(D^c)\) by `periodProjection_preserving`.
`Factorization.tendsto` applies `periodTrace_tendsto` to obtain the limit
\(\operatorname{tr}(LP)\).

For a family indexed by mixed words, `CoverPeriodModel.spectralAsymptotic`
allows a complex normalization depending on the word. It adds the scaled
limit to a `SpectralAsymptotic` for the scaled remainders with zero discrete
part. This preserves the slopes and the common spectral correction. The
factorizations, trace class bound and expansion of the remainders are inputs.
