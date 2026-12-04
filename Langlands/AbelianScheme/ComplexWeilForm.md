# Integral forms computing finite Weil values on complex periods

`IsComplexWeilForm P u W ε lam E` says that the integral bilinear form `E` on
the period lattice `u.periodLattice` of a complex abelian scheme `A` computes the
finite Weil values of a homomorphism `lam : A ⟶ W.dual P` into the actual dual
built from the dual presentation `W`. For every positive integer `n` and periods
`x, y`, the value `complexPolarizationWeilValue … lam n hn x y` must equal
`exp(2πi ε / n) ^ E(x, y)`. That value is the actual finite Weil pairing of
`exp(x / n)` with `lam (exp(y / n))`, read in `ℂ`. The exponent `E(x, y)` is an
integer, and the power is an integer power in `ℂ`.

The predicate packages the formula required by `ComplexPolarizationRiemannAt`
in `ComplexPolarizationRiemannStatement`: for a polarization `lam` and its
Riemann form `B`, that formula is `IsComplexWeilForm P u W ε lam B.integralForm`
with the inputs taken from `P` and `W`. The named premises are bundled as
`PolarizedFiniteLevel.Prerequisites` and the dual presentation as
`PolarizedFiniteLevel.DualWitness`.

The formula is the complex comparison of Weil pairings and Chern classes in
J. S. Milne, *Abelian Varieties* (1986, author revision 2022), §16,
Example 16.3, printed pp. 30–31, which states `e^λ_l(a, a') = ζ^{−E^λ(a, a')}`.
Milne cites D. Mumford, *Abelian Varieties* (1970), §24, p. 237, where the finite
form appears as `ē_n(π(u/n), φ_L π(v/n)) = (e^{2πi/n})^{−E(u, v)}` for periods
`u, v`. The exponent sign `ε` records the choice between `e^{2πi/n}` and its
inverse.
