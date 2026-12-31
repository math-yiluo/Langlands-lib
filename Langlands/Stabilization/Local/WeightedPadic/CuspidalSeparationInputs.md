# The cuspidal annihilator and finite-length induction

`TraceImage.Separation.Reduction` is an internal sufficient criterion for
`CuspidalSeparationStatement` in [TraceImageDescent](TraceImageDescent.md).
It uses the dimension filtration there to separate the issue of descent
of distributions from that of temperedness. The statements concern an
admissible twisted source over a characteristic zero nonarchimedean local
field in `Type`. The representation universe is arbitrary and the same
throughout.

## Two spans of distributions

`finiteTraces M` spans the twisted traces for the chosen Haar measure of
all smooth admissible representations of finite length with endomorphism
$A$ satisfying $\pi(\theta(g))A=\omega(g)A\pi(g)$. There is no condition
of invertibility on $A$ and no unitary structure is required.

For a source Levi chart $Q$ from $N$ into $M$, write $C_Q$ for its
normalized `constantTest` with the ambient character, and $I_Q$ for the
transpose. Then `finiteProper M` spans all $I_Q(t)$ with $t$ in
`finiteTraces N`, $N$ admissible and $\dim N<\dim M$ in Lie dimension.
Using arbitrary finite-length traces allows Jacquet constituents with
nonunitary exponents.

## Conditions

* `Stability` states that, for any natural number $n$, the full space of
  tests annihilating `below M n` is stable under `multiply e b` for all
  full lattice coordinates in universe zero and arbitrary functions $b$,
  and under left translation by every element of the ordinary center of
  the rational points. This is an auxiliary assertion. It is not a premise
  of `Reduction`.
* `FiniteLifts` strengthens `GradedJacquetStatement`. At each $n<\dim M$
  it requires finitely many admissible charts of dimension $n$ for which
  $I_i=I_{Q_i}$ satisfies `IsInduction`. The lifts $L_i$ of tests must
  take finite-length traces back to `finiteTraces` by precomposition.
  For each $x$ in `below M (n+1)` there are simultaneous tempered virtual
  traces $y_i$ such that $x-\sum_i I_i(y_i)$ lies in `below M n` and
  $x(L_i g)=y_i(g)$ for every $g$ killing `proper` in the corresponding
  Levi. A Jacquet trace realization would give the pullback condition
  provided the resulting twisted Jacquet traces have finite length.
* `FiniteInduction` asks for `finiteProper M ≤ finiteTraces M`. It records
  what is needed of finite length under parabolic induction and the
  character formula on arbitrary admissible finite-length data.
* `TemperedIntersection` asks that the intersection of `finiteProper M`
  with `traceSpan M e` be contained in `proper M`, for every full lattice
  choice as above. This is the compatibility needed between proper
  induction of arbitrary finite-length traces and proper induction of
  ordinary-irreducible tempered pairs. It is a separate representation
  theoretic assertion.

## Reason for the reduction

`Reduction` assumes `FiniteLifts`, `InductionRestrictionStatement`,
`FiniteInduction` and `TemperedIntersection`. For $f$ killing `below M n`,
induction in stages should make $C_i f$ kill `proper` on each Levi. The
lift formula then makes $f-\sum_i L_i(C_i f)$ kill `below M (n+1)`.
On the distribution side the corresponding subtraction is by elements
of `finiteProper M`. This suggests descending through the filtration on
finite-length traces before applying `TemperedIntersection` to the
original virtual tempered trace. The conclusion asks for the separating
space of tests with both stability properties. No realization of arbitrary
polynomial forms on the spectrum is assumed.
