# Exact order at one of the partial cuspidal pair L-function

`Langlands.Global.cuspidalPartialPairOrderOne` proves
`Langlands.Global.CuspidalPartialPairOrderOneStatement.{u, uQ}`. For two cuspidal
realizations with unitary central characters, it gives order \(-1\) at \(1\)
exactly in the equal-rank actual contragredient case and order zero otherwise.
It applies to every admissible finite omitted set and every supplied partial
L-function.
[Target statement](CuspidalPartialPairOrderOneStatement.md)

The proof applies `cuspidalPartialPairOrderOne_of_pairPole` to the completed
pole theorem `CuspidalPairPoles.cuspidalPairPole` and boundary nonvanishing
derived from squared-trace positivity.
[Completed pole theorem](CuspidalPairPoleProof.md)
[Order reduction](CuspidalPartialPairOrderOneReduction.md)

## Boundary nonvanishing

Determinant twists by the norm powers \(-a\) and \(-b\) make the two
realizations trivial on the split centre. The unitary central characters force
\(d = a+b\) to have real part zero. The auxiliary presentations with
irreducible admissible components are in the universe of the number field.
Their twists retain those properties. Enlarge the given set \(S\) to a
finite set \(S_0\) containing both twisted presentations' exceptional sets.

For the normalized pair, `partialPairContinuationReduction` constructs
a meromorphic partial function \(M\) outside \(S_0\) from the completed poles
and absolute convergence. On \(\operatorname{Re}s>1\), \(M\) is the exponential
of the double logarithmic Euler series. The series is continuous on each
right horizontal ray near \(1+i\theta\).
`landauAsymptoticsReduction` gives its normalized limit at \(1+i\theta\)
as \(1\) for a normalized contragredient pair at \(\theta=0\), and \(0\)
otherwise. The exponential identity rules out infinite meromorphic order
because \(M\) is nonzero on the ray. The boundary logarithm theorem gives the
same limit as the negative of the finite order, so uniqueness of limits
gives order \(-1\) or \(0\).
[Partial continuation](CuspidalPairPartialContinuation.md)
[Landau argument](CuspidalPairLandauOrders.md)
[Boundary logarithm theorem](../../Analysis/LogarithmicAsymptotics.md)

At every place outside \(S_0\), the certified finite factor of the normalized
pair is its spherical Euler factor. At \(s+d\) it is also the original Euler
factor at \(s\), by `finiteL_shift_eq_partialEulerFactor`. Since the shift is
imaginary, the translated function \(s\mapsto M(s+d)\) represents the original
partial Euler product outside \(S_0\) on the same right half-plane. Its
order at \(1+iy\) is the order of \(M\) at \(1+i(y+\operatorname{Im}d)\).
Restoring the finitely many factors in \(S_0\setminus S\) adds nonpositive
orders. The half-plane identity theorem transfers the resulting order bound
to the punctured germ of every supplied function for \(S\).
[Finite factor comparison](CuspidalPairPoleFiniteEuler.md)
[Finite enlargement and uniqueness](CuspidalPairBoundaryNonvanishingReduction.md)

## Exact order

The order reduction compares the supplied partial function with the
completed function of the normalized pair. It matches the Euler factors
outside \(S\), attaches the finite factors at \(S\) and the archimedean factors
on a common right half-plane, and applies the identity theorem to the
meromorphic germs. The omitted factors are holomorphic units at \(1+d\) by
finite and archimedean regularity, so the two orders agree. Actual
contragredience holds exactly when the normalized realizations are
contragredient and \(d=0\). The completed profile then gives a simple pole.
In the complementary case it gives nonnegative order, and the partial
boundary bound gives order zero.
[Completed-order comparison](CuspidalPartialPairOrderOneComparison.md)

## Sources

- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
  the Trace Formula* (1989), III.2 (2.2)–(2.3), printed p. 200 (PDF p. 214),
  states the shifted pole condition and the partial boundary behavior.
  Registered as `arthur-clozel-1989-base-change`.
- Jacquet–Shalika, *On Euler Products and the Classification of Automorphic
  Forms II* (1981), give the boundary behavior in Proposition (3.3),
  stated on printed p. 795 (PDF p. 20) with proof through p. 802,
  Proposition (3.6), pp. 802–804 (PDF pp. 27–29), and Theorem (3.7), p. 804
  (PDF p. 29). The logarithmic limit comparison corresponds to the proof
  of Theorem (4.1), displays (4)–(7), pp. 805–806 (PDF pp. 30–31).
  Registered as `jacquet-shalika-1981-euler-products-ii`.
- Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
  §11.7, printed p. 309 (PDF p. 320), gives the norm-shift identity,
  cites local regularity on \(\operatorname{Re}s\ge 1\), and states the
  completed pole theorem as Theorem 11.7.1. Registered as
  `getz-hahn-2024-automorphic-representations`.
- Shahidi, *On Certain L-Functions* (1981), Theorem 5.2, printed p. 353
  (PDF p. 58), gives the boundary nonvanishing assertion. Registered as
  `shahidi-1981-certain-l`.
- Sarnak, *Nonvanishing of L-functions on \(\operatorname{Re}s=1\)* (2004),
  §1, display (5), manuscript p. 3 (PDF p. 3), gives the four-factor product
  used in the squared-trace argument. Registered as `sarnak-nonvanishing-line-one`.
- Hardy–Riesz, *The General Theory of Dirichlet's Series* (1915), Theorem 10,
  printed p. 10 (PDF p. 26), gives the real-axis singularity criterion for
  Dirichlet series with nonnegative coefficients. Registered as
  `hardy-riesz-1915-dirichlet-series`.
