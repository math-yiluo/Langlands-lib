# Proof of the chamber cover

`parabolicCover` combines `adelicSiegelReduction` and `rootCoordinates`.
Write \(i:T\to G\) for the chosen maximal split torus and \(j:T_0\to T\)
for the torus map in the Siegel data.

## Representatives

Rational left saturation of the weak Siegel product gives a norm-one
representative \(g=u m a v\) for every quotient point. The factors
\(u,m,v\) range over fixed compact sets and \(a\) lies in the positive
torus with every simple character norm at least \(t>0\).
`exists_isCompact_conj_unipotent_of_generic` bounds \(a^{-1}ua\)
in a single compact set. The Levi factor commutes with the torus by the
centralizer identity of the Siegel data. Thus \(g=a y\) with
\(y=(a^{-1}ua)m v\) in a compact set. Its image by
\(y\mapsto\operatorname{Ad}(y^{-1})\) in row coordinates is compact by
`continuous_adjointRowMatrix`.

## Logarithmic coordinates

Put \(D=[k:\mathbb Q]\). For a character \(\chi\) of \(T\) use

\[
   L_a(\chi)=D^{-1}\log |(\chi\circ j)(a)|_{\mathbb A}.
\]

The character value is a scalar idele with finite part one and a common
positive archimedean entry \(s\). The normalized norm is \(s^D\).
Consequently each infinite place sees \(\exp L_a(\chi)\).
Multiplicativity gives additivity of \(L_a\), and
\(L_a(\alpha)\ge -|\log(t)/D|\) for every simple root \(\alpha\).

Extend the rational weight basis by scalar extension. Each basis vector
has the same unit coordinate vector over the adeles. Evaluating the actual
adjoint representation on these columns gives a diagonal matrix for \(a\).
Inversion changes the exponents to \(x_l=L_a(-w_l)\), and the row convention
puts this diagonal on the left of the compact matrix for \(y^{-1}\).
The signed root sums give the two possible signs for each \(x_l\).

## Contributing vectors

For a nonzero test value and a simple root \(\alpha\), parabolic avoidance
allows the last clause of `rootCoordinates` to be applied to \(X\).
The nonzero coefficient in the rational basis is also nonzero in the row.
Its multiplicity at \(\alpha\) is positive and its exponent has the
positive-sum form. This is the coverage condition derived from
Waldspurger (1997), §10.8, p. 222, (2).
