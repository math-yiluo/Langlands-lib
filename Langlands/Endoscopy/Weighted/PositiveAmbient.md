# An ambient group row with prescribed positive mass

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.8,
p. 127, the connected centralizer measure comes from the regular
endoscopic argument. The covering procedure of §4.4 then uses the
chosen measure. This construction allows a common positive subgroup
mass \(b>0\) in the original row.

`PositiveAmbient` specifies the regular integral formula in a single
ambient metric, with the ambient character and compatible subgroup and
quotient measures. The formula is required on compactly supported
locally constant tests when the integrand descends. For every rational
representative a topological group isomorphism identifies its connected
centralizer with the points of one torus \(T\). The mass condition is
imposed on the intrinsic set of elements whose successive \(p\)-power
iterates converge to one. The source of the common \(b\) and the
torus identifications must be supplied in applications.

`PositiveAmbient.volume` is \(c(T)b\), with \(c(T)\) the index of the
positive subgroup in the largest compact. `compactUnit_of_positive`
shows that dividing the original stabilizer measures by this volume
normalizes all the largest compact subgroups. `dividedOrbit` keeps
the ambient measure and multiplies the quotient measure by the same
volume. Its compatibility follows from `UnitQuotientMeasures.divide`.

`normalized` constructs `AmbientIntegrals` for the singleton row of
`InducedRegular.divideAt`. The chart, metric, character and
discriminant are unchanged. Scaling the quotient integral gives
the new distribution formula on all the indicated tests. This
permits compact-unit descent followed by `divided_transfer` to
recover the original normalization.
