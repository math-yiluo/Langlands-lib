# Fixed double cosets for twisted Jacquet traces

`TraceImage.Graded.Cells.Reduction` gives four sufficient conditions for
[`Mackey`](GradedJacquetInputs.md). These are internal statements obtained
by applying the support filtration of ordinary compact induction to the
operators in [TwistedInduction](TwistedInduction.md). This page describes
the proposed comparisons. The module states them without proving them.

## Cells and coordinates

Work over a characteristic-zero nonarchimedean local field in universe
zero. Write $G$ for the ambient rational points, $\alpha$ for the ambient
automorphism, and $\omega$ for the ambient character. Use charts $C,D$
with Levi groups $L,N$, parabolics $Q,P$, radicals $U_C,U_D$, inclusions
$i_C,i_D$, origin coordinates $z_C,z_D$ and positive roots $r_C,r_D$.
The order of the charts in `Cosets C D` gives $P\backslash G/Q$, with
induction from $D$ and restriction to $C$.

`Fixed` asks for a representative $x$ with $z_D\alpha(x)z_C^{-1}$ in
the same class. `Leading` asks for a representative with a `Transport`.
This consists of an isomorphism of the two Levi group schemes, its
continuous group equivalence $e:L\to N$ on points and an element $a\in N$
satisfying
$$
 x i_C(m)=i_D(e(m))x,\qquad xz_C=i_D(a)z_D\alpha(x).
$$
In particular the leading classes are fixed. Both predicates are existential
on representatives and refer only to the two measured charts.

## Normalized actions

For a smooth complex representation $\pi$ of $N$ with an endomorphism $A$,
`Intertwines` is the twisted covariance condition at the origin of $N$.
`coefficient` inflates $\pi$ to $P$ and includes the ordinary half modulus,
as in [InducedSections](InducedSections.md). `Model` requires a linear
equivalence with the compact induction of this coefficient, carrying the
group action to right translation. At $y=z_D\alpha(y')$ the twisted
operator must send a function $f$ to $\omega(y')r_D(1)A f(y')$. This is
`Induces` at $d=m=1$, with any parameter twist already absorbed in $\pi$.

The `Sections` at $x$ are compactly induced from $Q\cap x^{-1}Px$ to $Q$,
with coefficient pulled back by $q\mapsto xqx^{-1}$. This uses
`Geometric.orbitStabilizer` and `Geometric.stabilizerToInducing` at
$x^{-1}$ because `Geometric.orbitPiece` uses the inverse representative.
Write the restriction of a section as $v(q)=f(xq)$. To compute the action
at $z_C$, suppose
$$
 xq z_C=i_D(m)u z_D\alpha(xq'),\qquad u\in U_D.
$$
Left covariance removes $u$ and contributes $r_D(m)/r_D(1)$ times
$\pi(m)$. The origin law then gives the formula in `AtOrigin`
$$
 (Tv)(q)=\omega(xq')r_D(m)\pi(m)A v(q').
$$
`OrbitTrace` requires this operator and an admissible action on the actual
$U_C$-coinvariants of `Sections`. The action of $m\in L$ there is induced
by right translation by $i_C(m)$ times $r_C(1)/r_C(m)$. The operator at
the new origin is induced by $T/r_C(1)$ and must intertwine with the
character of $L$. The trace uses the given Haar measure of $L$.

## Four inputs to the reduction

* `Expansion` takes a finite-length admissible inducing representation
  with an intertwining operator and an admissible `Model`. For every finite
  enumeration by the subtype of fixed classes and every choice of their
  representatives it asks for an `OrbitTrace` per class whose sum satisfies
  `IsJacquetTrace` on the ambient model. This is the part where the action
  on support pieces can permute the orbits.
* `FullOrbit` identifies each such trace at a representative with
  `Transport` with `transported`, the trace on $\pi\circ e$ with operator
  $\omega(x)\pi(a)A$ and Haar measure of $L$. The character is evaluated
  at $x$ and the change of origin acts on the left of $A$. The equality
  requires cancellation of modulus factors on the radical quotient.
* `ProperOrbit` concerns a fixed class that is not leading, when the Lie
  dimension of $N$ is at most that of $L$. For finite-length admissible
  inducing data the trace must vanish or be the induction of a covariant
  distribution from one strictly smaller admissible source in $L$.
* `ParabolicConjugation` identifies the induction through $C$ of
  `transported` with induction through $D$ of the original twisted trace.
  It compares the two normalized constant terms without assuming the
  parabolics are conjugate under $x$.

All four inputs assume `AdmissibleCharacter` on the ambient source.
`ProperOrbit` and `ParabolicConjugation` also assume it on both Levi
sources. `FullOrbit` and `ParabolicConjugation` only require admissibility
of $\pi$ and the intertwining law on $A$. The four statements use the
same representation universe as the conclusion. The count in the intended
application is the cardinality of the leading subset of the fixed classes.
