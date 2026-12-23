# Rational parameters from jets at tame primes

`LeviQuotientChart.Represents` expresses that a quotient point $a$ evaluates
the invariants at every representative of a rational regular parameter $c$.
The lemma `Represents.unique` gives uniqueness of $c$ off the discriminant
whenever regular fibres are single orbits. For a chart intertwining the two
group actions up to Levi Weyl elements, `fixed_of_regularFibres` proves that
the orbit over a rational point is fixed under the twisted Galois action.
Indeed the transformed vector evaluates an invariant transported by the
group element at the Galois transform of the original value. Surjectivity of
transport and twisted rationality recover the same quotient point. The fibre
property identifies the two orbits.

The theorem `existsUnique_parameter_of_tameJet` applies this construction
in an unramified stage of degree one modulo the order of the acting group.
Start with a vector $X$ representing an integral regular parameter below.
Assume the ambient Weyl order is invertible and take a depth $n$ satisfying
`LeviJetDepth` for $X$. For a compatible chart and a system of polynomial
generators over a finite field of constants upstairs, require that a rational
quotient point agree with the transported vector on these generators to
valuation at least $|W_S|^2 n$, where $W_S$ is the Levi Weyl group.
There is a unique parameter upstairs representing this point. It is integral,
has the prescribed invariant jet and has a unique vector satisfying
`ToralMatch` with $X$ at depth $n$.

This deduction combines `TameLeviFibre` with the invariant jet estimates.
Polynomial evaluation extends the congruences to all invariants. The depth
bound survives unramified transport and forces a nonzero value of the
Levi discriminant. Lift the point by `regularFibres_of_unit`. The invariant
jet transfers integrality to the lift and gives a Weyl translate within
depth $n$ of the transported vector. The ambient root bounds make this
translate regular, so the fixed orbit defines a regular parameter. Finally
`existsUnique_match_of_sameJet` supplies the unique matching vector.
