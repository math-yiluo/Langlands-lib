# Additive exponential curves for contracted Lie vectors

`Langlands.Endoscopy.Weighted.GradedNilpotent.adjointExponentialExistence`
proves `AdjointExponentialExistenceStatement` in `AssociatedExponential`.
Let $K$ be algebraically closed of characteristic $p>3$, and let $G$ be an
affine connected reductive group over $K$ of split rank at most $N$ with
`WaldspurgerGood N p`. Suppose $X$ is in the sum of the strictly positive
Lie weight spaces for some cocharacter $\nu$. The construction produces a
single point over $K[T]$ whose evaluations $f(a)$ satisfy
$$
 f(a+b)=f(a)f(b),\qquad
 \operatorname{Ad}(f(a))=\sum_{i=0}^{p-1}\frac{a^i}{i!}(\operatorname{ad} X)^i.
$$

## Choosing the grading

The choice in `adapted` follows the proof of
`ContractedAdNilpotence.exists_ad_pow_eq_zero_of_isSepClosed`. Factor
$\nu$ through a maximal split torus, which is maximal over $K$, and choose
the base of its root datum making the resulting coweight dominant. The
root lines give a split pinning with this base. By
`cocharacterPositiveLie_le_principalFiltration`, $X$ belongs to $F_1$,
where $F_j$ sums the principal grades of height at least $j$. Write $M$
for `Ngo.coxeterBound` of the base minus one. A splitting identifies
the character lattice with a coordinate lattice of rank at most $N$.
`three_mul_coxeterBound_lt` then gives $3M<p$, hence $2M<p$.

## Constructing the curve

The argument uses only this grading and actual root subgroups. The
following modules develop the steps of `AdjointCurve.curve`.

* `AdjointCurveRoot` evaluates the divided powers of a root group in
  finite Lie coordinates. For a root vector $w$ of height at least
  $n+1$ it constructs a root curve whose adjoint polynomial $B$ satisfies
  $B'=(n+1)T^n\operatorname{ad}(w)B$. Its coefficient at $i$ sends
  $F_j$ into $F_{j+i}$.
* `AdjointCurveCorrection` uses the product rule to append such a curve
  to one with adjoint polynomial $A$ and equation $A'=LA$. Taking the
  tangent $w/(n+1)$ adds $\operatorname{ad}(w)$ to $L_n$ and preserves
  earlier coefficients. The coefficient $L_i$ remains in
  $\operatorname{ad}(F_{i+1})$.
* `AdjointCurveInduction` extends these corrections to sums of root
  vectors and uses them successively for $0\le n<M$. All required
  divisors are invertible. Since $F_{M+1}=0$, the result has
  $L=\operatorname{ad}(X)$ constant. Also $F_{-M}=\operatorname{Lie} G$,
  so $\deg A\le 2M$. This includes the case $M=0$.
* `AdjointCurvePolynomial` identifies this solution of degree below $p$
  and initial value $1$ by its coefficient recurrence. Translation of
  the same equation gives $A(a+b)=A(a)A(b)$.

## Additivity in the group

For fixed $b$, compare $t\mapsto f(t+b)$ with $t\mapsto f(t)f(b)$.
Substitution in $K[T]$ and multiplication of polynomial points give
polynomial representatives. Both curves start at $f(b)$ and their
adjoint actions agree by the preceding calculation. The theorem
`regularCurveAdRigidity` therefore identifies them, proving the group law.
No associated cocharacter or graded descent theorem enters the construction.
