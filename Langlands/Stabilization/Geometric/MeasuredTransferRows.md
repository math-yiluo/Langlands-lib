# Recovering the transfer row on finite Hecke tests

The normalized transfer factors in James Arthur, *A stable trace formula
I*, §8, (8.1), pp. 104–105, describe a linear combination of ordinary
orbital integrals. To compare a local splitting model with a product
level one can identify this distribution on a spanning set of tests at
the added places. The argument here applies to every source index of
the full group and its proper Levis.

Fix an enlargement $Y$ from $V$ to $S$. `finiteOrbitals` restricts its
orbital distributions to the finite Hecke space on $S\setminus V$,
using the indicated inclusion into the product tests. For a stable
index $d$ of $Y$, a datum class $\ell$ of a splitting model and a
bijection $e$ from its bounded classes to those of $Y$,
`MeasuredTransfer` requires

* the inclusion and a representative quotient measure with nonzero
  scale and convergent orbital evaluation for every bounded class, in
  the sense of `MeasuredClass`, and
* agreement of the distribution of $d$ with the combination of the
  restricted orbital integrals at $e(k)$ with coefficients
  $\Delta(\ell,k)$ on a set spanning the finite Hecke space.

`transferVector` uses the finite support of the splitting model's
factors. In `MeasuredTransfer.factor` the raw source of the original
case, the product stabilizer condition and the conjugacy measure
statement give linear independence of the restricted orbital
integrals by `RawSource.independent`. This uses the case's membership
in the resolved system. Both combinations on the enlarged class set
are finite. The transfer law for $Y$ identifies one with the
distribution of $d$, and transport by $e$ identifies the other with
the indicated combination for $\ell$. Agreement on the spanning set
gives equality as linear maps. Injectivity of linear combination now
gives equality of the coefficient vectors, including entries outside
their supports.

`StableLevel.factor_at` selects the original case of the full group
or the appropriate Levi. Given the comparison of individual weighted
orbital integrals as well, `measuredReindex` restricts the bijection
to the finite supports using `classReindex`. The argument requires
the distribution comparison on the stated tests. Equality just on
the unit would give only one scalar equation.
