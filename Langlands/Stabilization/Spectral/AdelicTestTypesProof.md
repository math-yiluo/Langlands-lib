# Compact types from translates

`adelicTestTypes` proves `AdelicTestTypesStatement`, an auxiliary
finite-type assertion for Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. II, X.5.3(v) and X.5.4.

## The cyclic compact representation

For an action \(\rho\) on a function space and a function \(f\), take
the span \(W\) of \(\rho(k)f\) over the compact group. If the orbit
map is continuous for pointwise convergence, then all orbit maps
in \(W\) are continuous, by linearity and translation of the parameter.
When \(W\) is finite dimensional, coordinate transport by a basis gives
the continuous representation in `CompactTypeData`. Any linear operator
\(L\) sending \(\rho(k)f\) to \(\rho(k)g\) for all \(k\) commutes with
\(\rho\) on \(W\). Its restriction to \(W\) is therefore an intertwining
map from this representation into the function space, with \(g=L(f)\)
in its image, so \(g\) lies in the corresponding type span. Operators
of this kind compose, and the identity gives \(g=f\).

## Finiteness and uniformity

At infinity the right translate span is finite dimensional by the test
condition. For the full compact subgroup, project its finite coordinates
into the projection of the compact omitted level for the empty set.
This level is compact by `AdelicLevels.compact_outside`, which
follows from `AdelicLevels.away_eq`. Only
finitely many left cosets of the open right stabilizing level meet this
projection. Thus the full span lies in a sum of finitely many translates
of the span at infinity. Applying this argument to the inverse function
\(x\mapsto f(x^{-1})\) and then inverting the variable handles the left
action. With the identity operator, the left and right types of a single
test give the first two assertions, for the compact subgroup at infinity
and for the full compact subgroup.

Right convolution intertwines the left translates, and left convolution
intertwines the right translates. In Lean the two linear maps on
continuous functions use `rightConvolutionEnd`, with inversion of a
kernel or conjugation by inversion as appropriate. A linear retraction
of the inclusion of continuous functions extends the maps algebraically
to all functions. Only their values on continuous translates enter the
argument. The left type from \(h\) and the right type from \(k\)
therefore suffice for both \(h*k\) and \(h*(g*k)\), independently of
the middle test \(g\).
