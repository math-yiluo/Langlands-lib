# Evaluation on the height slices of a source Levi

Arthur, *A stable trace formula III*, §3, pp. 28–30 and 37–39,
uses almost compact orbital classes for the ordinary and principal
stable terms. This module describes evaluation on those two kinds of
rows on a source Levi \(M\). It uses the discriminant-normalized
orbital chart `sourceChart M` and the rational logarithmic height
`twistedHeight M.α`. Its almost compact tests have a uniform
smoothness condition and compact height slices.

`SourceHeight` requires a stable class parameter, a locally constant
factorization of the regular height through this parameter, and orbit
representatives and finite-dimensional local test quotients over the
inhabited semisimple fibres. The Jordan decomposition property gives
an inhabited fibre over the parameter of every rational point.
Consequently a distribution supported over an uninhabited parameter
is zero.

An `Evaluations` family consists of linear rows on compact classes
which commute with cutting by a clopen set of parameters. The
ordinary evaluations have this property by the orbital cut formula.
For the stable rows the same formula holds because all representatives
in the stable sum have the same parameter. The annihilator `dual`
of the common kernel is the whole dual for ordinary evaluations and
the stable dual for the stable sums.

## Evaluation and extension

The cut identity implies that a row annihilates every class whose
ordinary regular germ is zero at its parameter. Evaluate a row on
an almost compact class by evaluating it on the compact component at
the corresponding height. `eval_ofCompact` recovers the original
row on a compact class. `eval_component` gives zero at the other
heights.

For a distribution \(\delta\) and an almost compact class \(u\),
`value` sums \(\delta(u_y)\) over the heights \(y\). The theorem
`Evaluations.value_eq` proves finite support of the summands for
every geometric \(\delta\) in `dual`. Given a linear form on
distributions, equality with that form follows from equality on
each inhabited fibre in `dual`, evaluated at the height of the
fibre. The proof uses finite parameter support and the stability
of `dual` under transposed clopen cuts to split the distribution.
Each piece contributes only at its own height by local constancy
and the ordinary height component formula. Additivity of finite
sums then proves the result.

The assertion concerns evaluation on the almost compact source
quotient. A central character condition on a representative and
cuspidality of its class are separate requirements.
