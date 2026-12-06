# The shifted Weyl character identity at a rational torus point

Module `Langlands.GroupScheme.Rational.WeylCharacterIntegralShift`, namespace
`Langlands.GroupScheme.SplitPinning`.

Let `p` be a split pinning of an affine group scheme over a field `k`. For a
rational point `s` of the split torus, `p.rationalAlternant s δ` evaluates the
Weyl alternant of the character `δ` at `s`. Each Weyl group element contributes
the evaluation of its translate of `δ`, weighted by the determinant of its
action on the integral character lattice. The theorem
`rationalAlternant_eq_finsum` states this evaluation as a finite sum.

In characteristic zero, `p.WeylCharacterIntegralShiftTraceStatement` gives
the following identity for a highest-weight matrix representation `r` of
highest weight `lam` and a shift `δ` pairing to one with each simple coroot.

\[
   J_\delta(s)\mathop{\rm tr}(r(s)) = J_{\mathrm{lam}+\delta}(s).
\]

Here \(r(s)\) is the rational matrix action after inclusion of the torus.
The product form applies to every rational torus point, including zeros of
the alternant.

`weylCharacterIntegralShiftTrace` applies evaluation at `s` to the group
algebra identity `alternant_mul_weightMultiplicity_of_freudenthal`, using
`freudenthalMultiplicityStatement`. Evaluation first extends integer
coefficients along `Int.castRingHom k` and then applies
`SplitCharacterPoint.pointLift` to the rational affine point. After scalar
extension, the coefficient function is `p.formalCharacter r` because both
functions give the dimensions of the weight spaces. The theorem
`formalCharacter_sum_eq_trace` identifies the evaluated formal character with
the matrix trace.
