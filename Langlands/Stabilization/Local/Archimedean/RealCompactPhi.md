# The real compact constant term

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.8, pp. 1078–1079, Proposition (i)–(ii) and the first remark following
it, give the pairing and finite compact type bound for
${}^c\phi_{\tilde M}^{\tilde G}$. The proof refers to VIII.1.3, especially
p. 941 on Weyl symmetry, finite spectral support and Paley–Wiener inversion.

`RealCompactSpectrum` uses `SimultaneousTransfer.Tests` in fixed Haar
coordinates. The intended `G.Test` and `M.Test` are compact smooth tests
finite under both compact actions. `M.Q` is the quotient of `M.Test` by the
common kernel of its orbital forms. The form `trace i x` on this quotient
represents the trace of an elliptic datum indexed by $i$ after twisting by
$2\pi i x$ and inducing to $\tilde M$. The spectral labels group the inducing
families into types. `spectrum` records all these unitary coordinates using
`CompactTransfer.Spectrum`. The Weyl identifications include scalar changes
of normalization and are required to respect the traces.

`Represents` is the equation
$$
 I^{\tilde M}(\operatorname{Ind}_{\tilde R_i}^{\tilde M}
       (\tilde\pi_{i,2\pi i x}),{}^c\phi_{\tilde M}^{\tilde G}(f))
   ={}^cJ^{\mathrm{rat},\tilde G}_{\tilde M}
      (\operatorname{Ind}_{\tilde R_i}^{\tilde M}(\tilde\pi_{i,2\pi i x}),f).
$$
The right side uses `RealInducer.compactJ`, with the two Euclidean measures
and signs of `ChamberTransform`. `compactPhi` selects the uniquely
characterized linear map from compact tests to compact orbital classes.

`RealCompactPhiStatement` is a conditional realization result. It assumes

* `RealInducer.Regular` for each family and `Matches`, the change of
  variables for the given Weyl identifications on the original characters,
* `PaleyWiener`, meaning spectral injectivity and realization of arbitrary
  families of positive Fourier transforms of smooth compact height profiles
  with finitely many active labels and the given Weyl symmetries,
* a covering by the compact type subspaces `types Ω` and `FiniteOnTypes`,
  meaning that for each $\Omega$ the integrated operators vanish off finitely
  many labels almost everywhere on the selected deep slices for every test
  of those types.

The result gives existence and uniqueness and the pairing for `compactPhi`.
Any scalar relation between two induced traces as forms on the quotient
holds for the corresponding compact characters, including equality for two
presentations of the same induced character. For any target type subspaces
satisfying `Spectrum.TypeComparison` the result also gives a single finite
$\Omega_M$ for all tests of types $\Omega$. The group-specific realization
of the spectral and type hypotheses and the extension to almost compact
tests are separate from this result.
