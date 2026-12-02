# Adelic Poisson summation in the regular trace pairing

`adelicTracePoisson` proves `AdelicTracePoissonStatement`. Let `A` be a finite-dimensional
simple algebra over a number field `F`, and write `A(𝔸) = 𝔸_F ⊗[F] A`. A scalar basis
`b` identifies this space with adelic rows. Suppose `Φ` in these coordinates is an adelic
Schwartz–Bruhat function and `ψ` is a standard additive character of `𝔸_F`. For any nonzero
`c ∈ F`, take the Fourier transform with the pairing `ψ(c · Tr(L_(y x)))` and the additive
Haar measure transported from the covolume-one measure on adelic rows. The resulting Fourier
values at the rational points have sum equal to the sum of the values of `Φ` at those points.
In a central simple algebra of degree `n`, the choice `c = 1/n` uses the reduced trace.

The proof uses the basis `b` for the variable of integration and the regular-trace duality
`regularTraceDual` for the rational frequencies. The frequency row attached to `y ∈ A` has
entries `c · Tr(L_(y b_j))`. This gives a bijection from `A` to the rational rows because the
regular trace pairing is nondegenerate. Scalar extension preserves the trace of left
multiplication, so the Fourier integrand at `1 ⊗ y` is exactly the ordinary adelic row Fourier
integrand at that frequency row. The rational embedding in the argument of `Φ` likewise
corresponds to the coordinatewise rational embedding on rows. The proof applies
`EqualAnalytic.hasSum_poisson` and reindexes the series by these two bijections.

The source of the trace-pairing application is Weil, *Basic Number Theory*, 2nd ed. (1973),
Chapter XI, §2, printed pp. 203–206. The proof there applies the adelic Poisson summation
formula of Chapter VII, §2 to functions on the simple algebra. The coordinate argument
here proves the additive summation identity used in that application.
