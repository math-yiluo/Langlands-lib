# Stable local trace formula on a real torus chart

`RealStableTraceStatement` is the induction step of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, IX.8.5, printed
pp. 1124–1127 (PDF 564–567). The application has a quasi-split group with
inner twist, a Levi and an elliptic maximal torus. The formula here is local
in the choice of geometric tests and uses supplied common spectral indices.

## Geometric side

`realInvariantRow` takes the top invariant integral at each ambient group.
`RealInvariantRows.ordinary` uses the normalized weighted integral and the
proper Levi subtractions on a representative. `realStableRow` applies the
recursive `StableSystem.stable` to these ordinary rows in the common bottom
Levi orbital span. Thus the integral here is the invariant weighted integral
of IX.8.5 with stable subtraction, distinct from the compact variant of IX.6.5.

In `StableTraceChart`, `Z` with `vol` models the torus with its measure.
`test a` is the auxiliary function and `control` specifies its discriminant
scale and seminorms. In the application take smooth tests compactly supported
in the regular open set, with the control of IX.8.4 (i)–(ii). The finite
index `X` models the double classes of p. 1124. `ordinaryDist i x` uses the
normalized `WeightedAmbient.generator` for the supplied orbital datum at
$x$ in class $i$, transported into the common span by the span equality.
`stableDist x` is their sum. The application supplies the representatives
of the rational orbits in the stable class, with compatible centralizer and
Levi measures. These choices and the stable-class interpretation of the sum
are geometric input. The statement works for arbitrary such families of
orbital data satisfying its hypotheses.

`K.classes` consists of ordinary classes admitting a representative with
finite-dimensional span under two-sided compact translates. `stableClasses`
is their image by the stable projection. `pairing` integrates the auxiliary
test times the recursively defined stable row at `stableDist x`, evaluated
on such an image class.

## Spectral identity and assumptions

The `input` integrals are (1) for each rational class and the unweighted
stable integrals in (2) on the actual transferred classes. Their integrands
are assumed integrable. On the nonzero set of each test assume the kernel
criterion `Descends` for the sum of orbital generators, the stability input
of MW V.1.4. Assume the incoming expansions of these integrals, from IX.8.4
with conjugation of the tests and IX.8.5 for the smaller groups. A `Piece`
includes control of that test change (including the scale comparison on
p. 1127), rapid estimates, a matrix implementing basis change or transfer
as in (3)–(5), and integrable transformed products. Character evaluations
on the incoming side include the necessary transfer. `U` supplies common
columns with finite character support on each test. In the application one
uses the unions of affine planes on p. 1126 with `s` the columns of the
stable basis. The construction and uniform finiteness of these unions per
basis element are external to this fixed-index implication.

Assume the stable projection on finite tests has a section killing all
unstable columns, the consequence of MW IV.2.4 used on p. 1127. The characters
on `s` are evaluated on the section. For stable characters this is their
usual evaluation on the quotient. Given `TraceEstimatesStatement`,
`TraceMatrixStatement` and `TraceCombinationStatement`, the sum of the
pushed ordinary coefficients **minus** the sum of the pushed proper stable
coefficients weighted by `S.coeff` satisfies the rapid estimates on `s`.
For each auxiliary test, the sum of the integrals of these coefficients
times the retained characters converges to `pairing`, as in (iii). No
uniqueness or Weyl symmetry is asserted for the stable basis in IX.8.5.
