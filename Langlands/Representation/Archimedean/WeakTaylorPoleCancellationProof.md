# Proof of weak Taylor pole cancellation

For each fixed input, the proof chooses a basis and coordinate functionals
of a finite-dimensional subspace containing the operator values near zero.
Taking the factorial-normalized scalar derivatives in those coordinates
produces a vector representing the derivative against every algebraic
linear functional. The dual separates vectors, so additivity and homogeneity
of these derivatives give Taylor coefficient maps.

The Taylor coefficient of the composite in degree \(d<q\) is zero by the
order of \(b\). Induction on \(d\) removes all terms of its Cauchy product
except the reverse operator at zero applied to the forward coefficient
of degree \(d\). Injectivity at zero makes this coefficient vanish.
`weakTaylorNormalization` then divides out \(z^q\) and gives the shifted
coefficients.
