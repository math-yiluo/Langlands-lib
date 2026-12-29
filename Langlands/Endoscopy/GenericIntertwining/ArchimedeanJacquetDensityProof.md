# Recovering a Jacquet density from the Whittaker law

`jacquetDensityRigidity` proves `JacquetDensityRigidity` by testing the
integral on sections supported in the open cell.

Fix a smooth inducing vector \(v\). Take \(a\) in the character subgroup
of the form \(w m w^{-1}\), with \(w\) the long representative and \(m\)
in the zero Levi. For \(y\) in the integration subgroup translate the
section by \(u=ay\). The change of variables
\(T(n)=a^{-1}na y\) preserves the integration measure by `density_change`.
Indeed, transport to the opposite radical reduces this to invariance of
Haar measure under zero Levi conjugation and right translation.
The right covariance of the section at \(m^{-1}\) contributes the
operator \(\sigma(m)\) by `density_section`.

Use `exists_section_on_opposite` to prescribe a smooth compactly supported
scalar profile times \(v\). After the change of variables the two sides of
the Whittaker identity test continuous scalar densities against the same
profile pulled back along \(T\). The lemma `density_test` shows that these
densities agree at the identity. Otherwise, divide their difference by
its nonzero value there. Its real part stays positive in a neighborhood.
A smooth nonnegative bump in the ambient algebra, supported in the units
and localized to this neighborhood in the chart, gives a strictly positive
real integral by full support of Haar measure. This contradicts the test
identity.

Since \(T(1)=y\), cancelling the character factors gives
\[
 K(1)(\sigma(m)v)=\chi(a)K(y)(v).
\]
Taking \(m=a=1\) proves constancy on smooth vectors. Taking \(y=1\)
gives the inducing character law.
