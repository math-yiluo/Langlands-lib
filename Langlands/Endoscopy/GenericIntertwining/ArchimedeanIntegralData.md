# Comparing prescribed normalizations of an individual integral

`WeylLift.IntegralData` records a quotient measure finite on compact sets,
its translation and conjugation laws, and the scalar multiplying the
integral with a meromorphic presentation. These are inputs to the
normalization problem for one lift. `Normalizes` asks a meromorphic
operator family to satisfy the smooth integral comparison of
`ArchimedeanLiftIntegral` for these data.

Two families realizing these data agree meromorphically. Indeed, each has
an underlying continuation of the integral. The measure law and existence
of opposite representatives give uniqueness of the two continuations,
so the comparisons with the same multiplier imply `IntegralData.agrees`.
Unitarity then gives equality of all smooth operators at each parameter
regular for both families.

`D.Matches μ c` allows a positive change of scale. It asks for \(r>0\)
with \(D.\mathrm{measure}=r\mu\) and \(rD.\mathrm{scalar}=c\) on a
nonempty open parameter set. `Matches.normalizes` scales the underlying
continuation by \(r\). On the common regular part of that open set the two
scaled operators agree by the scalar comparison, and meromorphic
uniqueness extends this equality. Thus a smooth realization for \(\mu,c\)
also realizes \(D\).

`ofRoot` constructs data for the volume in common root coordinates.
For a given target label \(v\) and lift \(w\), take the source label with
representative \(\dot w^{-1}\dot v\). Its ratio with \(v\) is \(w\), so
the finiteness and measure laws come from `ArchimedeanRootMeasures`.

Finally `Composes.of_integrals` combines the three individual uniqueness
results with `Composes.transfer`. Under unitarity and intermediate
admissibility, the product for one realization implies the product for
all realizations of the same three prescribed integrals on their respective
common regular domains.
