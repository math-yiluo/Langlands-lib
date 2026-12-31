# Ordinary transfer from Lie units and local group data

`OrdinaryTransferReductionStatement` is an internal reduction over a
characteristic-zero nonarchimedean local field $F$ in universe zero.
It combines [Lie normalization](LieNormalization.md),
[the construction of compatible measures](CompactKernel.md),
[ordinary transfer near the identity](OrdinaryNeighborhood.md) and
[semisimple descent](SemisimpleDescent.md).

## Premises from Lie theory

* The `LieTrace` fundamental lemma for Lie algebras,
  [`OrdinaryUnitStatement`](../LieTrace/OrdinaryUnit.md), is the uniform
  large residue characteristic identity for the two hyperspecial Lie
  indicators. Its bound depends on the rank bound. It uses the unramified
  group measures and corresponding stabilizer measures, with the fourth
  term absorbed into normalized orbital integrals.
* The `LieGlobal` comparison theorem
  [`OrdinaryKernelStatement`](../LieGlobal/OrdinaryKernel.md) passes from
  that unit identity to the ordinary kernel comparison for all the local
  fields in the conclusion.
* The `LieKernel` existence theorem
  [`KernelExistenceStatement`](../LieKernel/Existence.md) gives the
  regular Fourier kernel for fixed coherent orbital measures.

These statements carry the Lie unit normalization of Waldspurger,
*L'endoscopie tordue n'est pas si tordue, intégrales orbitales*,
§§1.6, 4.7 and 4.9, and the kernel comparison of *Le lemme fondamental
implique le transfert*, §§1.1–1.4, as specified in the linked modules.
The residue characteristic bound in the unit premise does not restrict
the field of the group transfer problem.

The `Tempered` premises are `ExponentialRelativeFactorStatement`,
`ImageDescentStatement`, `GeometricChartStatement`,
`SmallStableStatement`, `StableDiscriminantStatement`,
`OrdinaryCutoffStatement`, `QuasiSplitRowsStatement` and
`OrdinarySourceChartStatement`. They provide the comparisons of factors,
images, regular and stable classes, discriminants and neighborhoods used
by the two exponential reductions.

## Data for one problem at the identity

`OrdinaryGroupData A` requires trivial twists on the source, the target
and its auxiliary extension, and trivial source character. It specifies
the ordinary context through the quasi-split inner form, root
compatibility, existence of relative Lie values for pairs of diagrams,
toral auxiliary choices in the spectral topology and an absolute group
factor $\Delta$. The row, lift and matching-locus conditions identify
the relevant ordinary group images. Near the auxiliary identity, for
all rows and the chosen source representatives, one scalar
$b\in\mathbb C^\times$ relates the raw factor to
$b\,\Delta(\pi(\gamma_1),\delta)$.

The data prescribe positive compatible compact masses on the three
regular Lie loci. On exponential pairs the full source stabilizer Haar
measure must have the specified mass on the largest compact subgroup.
The target condition uses the projected neutral subgroup where it equals
the full centralizer. There is no prescribed Lie kernel, coefficient
function, exponential chart or Lie transfer in these data.

The first conclusion is `Descent.AtIdentity A`. Each source test has a
matching auxiliary test on all rows sufficiently close to the auxiliary
identity, with the neighborhood allowed to depend on the source test.

## All rows

Take `Descent.Parameters` with zero-dimensional target parameter space.
Near each parameter assume that all matching loci are empty or supply
a semisimple chart with the relative factor comparison, orbital
restrictions for every source test, stable lifting and `OrdinaryGroupData`
on every lower branch. These hypotheses apply to the centralizers. The
ambient problem need not itself be ordinary.

For each source test $f$ there is one auxiliary test $g$ in the prescribed
central character space with `Matches A.A f g`. Thus for all required
rows and transversals, in the [raw convention](Matching.md),
$$
 SO_{\gamma_1}(g)=\sum_{\delta}
    \mathrm{rawFactor}(A.A,\gamma_1,\delta)\,O_\delta(f).
$$
The reduction leaves the construction of the semisimple charts, the
restriction and lifting identities, and the specified group data as
hypotheses. It gives no unconditional existence assertion for arbitrary
factor functions.
