# Rational continuations for split simple-algebra zeta tests

Godement–Jacquet, *Zeta Functions of Simple Algebras* (1972), Theorem 3.3,
printed pp. 30–31, give absolute convergence and rational continuation
for the direct and the Fourier-dual zeta integrals of Schwartz–Bruhat
tests and matrix coefficients of an irreducible admissible representation.

## Statement

`SplitSimpleAlgebraZetaContinuationsStatement` concerns a finite
extension `F` of `ℚ_p` with a local-field topology, residue cardinality
`q` and normalized absolute value `|·|`, and a central simple `F`-algebra
`B` together with an `F`-algebra isomorphism `B ≃ M_n(F)`, `n = k + 1`.
`B` carries its module topology and Borel σ-algebra. Let `ψ` be a
nontrivial continuous unitary additive character of `F`
(`UnitaryAdditiveCharacter`) and let `π` be an irreducible admissible
complex representation of `Bˣ`.

The statement asserts that there is one additive Haar measure `μ` on `B`
serving every pair of a test and a coefficient: for every Schwartz–Bruhat
test `φ` on `B` and every `f ∈ simpleCoefficients π`, that is, every
smooth matrix coefficient of `π` on `Bˣ` extended by zero to the
non-units of `B`, there are rational functions `R` and `Rd` with
`HasShiftedSimpleZetaValue q |·| n μ φ f R` and
`HasShiftedSimpleZetaValue q |·| n μ φ̂ f̌ Rd`, where
`φ̂ = simpleFourier ψ n μ φ` and `f̌(x) = f(x⁻¹)`. Here `Z(φ, s, f)` is the
integral of `φ(x) f(x) |Nrd x|^(s − n)` against `μ`. Each of
`Z(φ, s + (n − 1)/2, f)` and `Z(φ̂, s + (n − 1)/2, f̌)` converges
absolutely on some right half-plane and agrees there with its rational
function evaluated at `q^(−s)`. The module
`DivisionZetaPlaceContinuations` transports these continuations to an
arbitrary additive Haar measure.

## Proof

`splitSimpleAlgebraZetaContinuations` derives the two assertions from the
normalized analytic data of the corresponding matrix model. The split
chart sends the reduced norm to the determinant and transports the unit
Haar measure obtained from the additive zeta density. Haar uniqueness
then transfers absolute convergence from the matrix group. For the dual
convergence assertion use the transpose on the additive matrix space,
which preserves the rectangular measure and determinant. The
reduced-trace Fourier formula and the split integral formulas identify
the two shifted integrals with scalar multiples of their matrix
counterparts. The scalar multiples of the matrix rational continuations
therefore give the requested continuations.
