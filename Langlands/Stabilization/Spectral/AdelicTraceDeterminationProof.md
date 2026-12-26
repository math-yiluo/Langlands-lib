# Recovering the coefficients of a semi-finite combination

`adelicTraceDetermination` proves `AdelicTraceDeterminationStatement`.
The proof implements the finite-type independence step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.3–4, pp. 1208–1213, by varying an operator between two
fixed test operators.

## Fixing the two outer tests

By `adelicUnitTest` any one test has omitted units for every sufficiently
large set of places. Thus agreement in the statement implies equality
on each test (`AgreeOnUnitTests.apply`). Fix an index \(i\). Write \(T_h\) for an ordinary integrated
operator and \(U\) for the twist in a representation. We can choose
tests \(h,k\) for which \(B=T_k U T_h\) is nonzero on the core of
representation \(i\). Indeed, if all these composites vanish there,
density and continuity imply that \(T_k U\) kills every image of a
test operator. It kills their span and hence the full space. Surjectivity
of \(U\) forces every \(T_k\) to vanish, contradicting simplicity of
the core.

By `adelicTestTypes` one pair of compact types suffices for \(h*k\)
and \(h*(g*k)\) for all \(g\). At fixed infinitesimal character,
take the union of the finite sets visible to those types in the
two families and adjoin \(i\). At either fixed label in the statement,
all terms outside this set vanish on these tests.

## Interpolation

For every index in the finite set form \(B_j=T_{k,j}U_j T_{h,j}\).
Cyclicity of the finite-rank trace identifies the character on the
two kinds of tests with \(\operatorname{tr}(B_j)\) and
\(\operatorname{tr}(T_{g,j}B_j)\). The sum of these traces weighted
by the coefficient differences vanishes. The same holds with any
word of the free test algebra acting on the left of \(B_j\).
Indeed, multiplication of two generators acts as convolution, and
`vanishes_on_words` inducts on the algebra operations, retaining
vanishing after one additional generator on the right.

Discard indices with \(B_j=0\). On the remaining pairwise inequivalent
simple modules `finiteRankSeparation` gives an algebra element with
translated trace one at \(i\) and zero elsewhere. The vanishing sum
now says the two coefficients at \(i\) agree. This proves both
fixed-label implications, `fixed_label_iff` and `fixed_part_iff`; for
the parts, `trace_part` writes the trace of a part as one sum over the
indices. The reverse implications follow by substitution.

## The whole trace

The difference of the two families is semi-finite (`isSemiFinite_sub`).
Take maxima of the real bounds and unions of the finite sets in the
finiteness conditions. At each infinitesimal character the trace
subtracts by finite support on a test (`traceAt_sub`). Absolute
convergence then gives subtraction for the outer sum as well
(`trace_sub`). Apply `adelicMultiplierSeparation` on the
whole test space, using the assumed peaks, to deduce equality of
traces at each infinitesimal character. The first assertion applied
at the character of each index gives equality of the two families.
