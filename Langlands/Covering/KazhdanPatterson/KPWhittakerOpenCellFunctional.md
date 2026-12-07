# Jacquet functionals of a genuine principal series on the open cell

This file specializes the Jacquet functionals of `KPWhittakerJacquetFunctional` to
the principal series of the Kazhdan–Patterson cover of \(\mathrm{GL}_{r+1}\)
induced from a genuine smooth representation \(\tau\) of the covered torus.

## The open cell

`singletons_reversePermutation_symm` identifies the inverse of the block reversal
permutation of the singleton shape with the reversal `Fin.revPerm`.
`kpOpenCellRepresentative` is the section lift of that permutation matrix, so its
projection is the matrix of the longest permutation
(`projection_kpOpenCellRepresentative`). The stabilizer of its double coset in the
split Whittaker subgroup is trivial (`kpOpenStabilizer_eq_one`), which gives the
`Subsingleton` instance `kpOpenCellStabilizer_subsingleton`.

## Localization

`kpOpenCellLocalization` is the localization of the
\((U,\theta_\psi)\)-coinvariants of the principal series onto the open cell, with
lifts of compactly supported functions on the cell. It applies
`smoothInducedSurvivingOrbitEquiv` to an ordering of the Bruhat double cosets
supplied by `kpOrbitOrdering`. Every other double coset is killed by
`kpNonOpenCell`: its stabilizer contains an element acting trivially through the
inducing representation on which the Whittaker character is nontrivial. The
ordering is chosen by `Classical.choose`, and the localization is transported to
`kpOpenCellRepresentative` along the equality of representatives.

## Whittaker functionals

For a measure on \(U\) that is right invariant and finite on compact sets, and a
linear form \(\ell\) on the space of \(\tau\), the Jacquet functional
`openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ τ) μ ℓ` is a
Whittaker functional for \(\psi\) on the principal series
(`openOrbitJacquetFunctional_mem_kpWhittakerFunctionals`).

`exists_openOrbitJacquetFunctional_eq` states that if \(\tau\) is finite
dimensional and the measure is moreover positive on open sets, then every Whittaker
functional is the Jacquet functional of some linear form \(\ell\). The proof shows
that \(\ell\mapsto\Lambda_\ell\) is an injective linear map from the dual of \(\tau\)
to the Whittaker functionals. Injectivity uses the test vectors on a compact open
subgroup inside the kernel of the Whittaker character
(`openOrbitJacquetFunctional_injective`). The dimensions agree: the Whittaker
functionals are the dual of the twisted coinvariants
(`Whittaker.functionalsLocalizationDualEquiv`), and the coinvariants are
isomorphic to the space of \(\tau\) (`kpWhittakerCoinvariants`).

## Provenance

This is the description of the Whittaker functionals of a genuine principal series
by the integrals \(\lambda_\eta\) in Kazhdan and Patterson, *Metaplectic forms*
(1984), §I.3, printed pp. 74–75, which together with Lemma I.3.1 proves their
Lemma I.3.2. Here \(\lambda_\eta\) is replaced by the Jacquet functional of an
arbitrary linear form on the inducing space.
