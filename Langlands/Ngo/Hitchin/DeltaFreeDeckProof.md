# Constancy of the cameral defect on pointed strata for a free outer action

`Langlands.Ngo.Hitchin.deltaConstantOnStrataFreeDeck` proves
`DeltaConstantOnStrataFreeDeckStatement`. This is Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemme 5.6.1 (printed p. 100), for `cameralDelta` when the order of \(W\) is
invertible in the ground field and every nontrivial element of \(D\) moves every geometric
point of the splitting cover \(P\). The order of \(D\) may be divisible by the
characteristic. The theorem proves both assertions: invariance under extension of
algebraically closed fields, and constancy of the value on each stratum of the pointed base.

## The general criterion

`Langlands.Ngo.defect_on_strata_free` is the free form of `defect_on_strata` from
`Langlands.Ngo.DeltaStrataConstancy`. Its setting is a family \(y:Y\to A\) with an action
\(\rho\) of \(W\rtimes D\) over \(A\), where \(A\) lies over a field \(k\) and every base
change of \(y\) is a reduced curve family. Assume:

- \(|W|\) is nonzero in \(k\);
- for every algebraically closed field \(K\) and every \(K\)-point \(b\) of \(A\), an element
  of \(W\rtimes D\) that fixes a \(K\)-point of the fibre over \(b\) lies in \(W\).

The conclusion is the same as in `defect_on_strata`: the fibrewise defect is
extension-invariant, and its value is constant on the strata of every radicial
stratification once equivariant normalizations exist after every base change.

The proof follows `defect_on_strata`, with `local_constancy_free` (from
`Langlands.AlgebraicGeometry.NormalizationDefect.LocalFree`) in place of `local_constancy`.
For a local base, every geometric defect equals the single number `rankW M κ / |D|`. Here
`rankW M κ` is the rank of the \(W\)-fixed part over the local ring. The image of \(|W|\) is a
unit in every ring over \(k\). Extension invariance follows by taking the first field as the
local base. Constancy on strata follows from `delta_on_strata`.

## The main theorem

The proof copies `deltaConstantOnStrata` (module `Langlands.Ngo.Hitchin.DeltaConstancyProof`).
`splitCameralFamily_geometry` gives two cases.

- The splitting scheme is empty. Then the split cameral family is empty, and
  `fibrewiseNormalizationDefect_of_isEmpty` gives the value zero everywhere.
- Otherwise the split family satisfies the reduced curve family hypotheses after every base
  change. It also acquires an equivariant normalization from any cameral normalization.

In the second case, `defect_on_strata_free` applies to the split cameral family with
\(A\) the regular base. Its stabilizer hypothesis is
`splitCameralFamilyAction_stabilizer` from `Langlands.Ngo.Hitchin.DeltaDeckStabilizer`. A
geometric point of a fibre fixed by \(g\) maps to a geometric point of \(P\) fixed by the
image of \(g\) in \(D\). The freeness hypothesis of the statement then forces that image
to be trivial. The universal cameral normalization and the pullback along
`forgetToRegular` are used as in `deltaConstantOnStrata`.
