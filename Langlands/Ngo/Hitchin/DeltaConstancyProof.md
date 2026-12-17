# Constancy of the cameral defect on pointed strata

`Langlands.Ngo.Hitchin.deltaConstantOnStrata` proves
`DeltaConstantOnStrataStatement`, the formulation of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemme 5.6.1, printed p. 100.
It proves both extension invariance and constancy of the value pulled
back to each stratum of the pointed base.

Write \(U\) for `regularBase`, \(G=W\rtimes D\) and \(Y\to U\) for the
split cameral family. The coefficient space over a field \(K\) is the dual
of \(K\otimes_{\mathbb Z}L\) with the contragredient action. The defect is
defined using invariants in its tensor product with the sections of the
normalization quotient, taking the infimum over normalizations and lifts
of the action.

By `splitCameralFamily_geometry`, either the finite étale splitting scheme
is empty or the split family satisfies the reduced curve family hypotheses
after every base change and acquires an equivariant normalization from any
cameral normalization. In the empty case the split family maps to the empty
scheme. `fibrewiseNormalizationDefect_of_isEmpty` gives value zero everywhere.

In the other case \(|G|=|W||D|\) is invertible over the ground field.
`defect_on_strata` in `Langlands.Ngo.DeltaStrataConstancy` gives extension
invariance and the criterion for constancy. Its local comparison uses the
finite locally free direct image of the normalization quotient and its base
change isomorphism. Comparison with an arbitrary normalization of a fibre
intertwines the lifted actions. Averaging over \(G\) shows that every
geometric defect on a local base equals the rank of a single fixed module.
This applies also to an extension of algebraically closed fields by taking
the first field as local base.

Let \(p:N\to U\) carry the universal cameral normalization. Its universality
supplies a cameral normalization after every pullback to \(N\), and the
split construction supplies the equivariant family needed for the criterion.
The pointed normalization is the pullback of \(p\) along `forgetToRegular`.
On each integral stratum, finite surjectivity lifts specializations from
the generic point. The local comparison at the lifted specialization then
gives equality with the value at the generic point, as required.
