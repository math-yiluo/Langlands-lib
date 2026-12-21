# The correction of the Tits lifts on a stabilized Arthur parameter

`arthurLifts` proves `ArthurLiftsStatement`. Faithfulness and the matrix
of the signed identity give the identity lift. For $a$ followed by $b$,
`ClassicalTits.productLaw` applied to the three prescribed matrices gives
a `Correction`. Its cocharacter is the sum of the positive absolute
coroots sent to negative coroots by $a$ and back to positive ones by $ba$.
Writing $t_a$ for the representative of the lift, the correction gives
$t_{ba}=t_b t_a z$ with $z$ central in the source Levi and $z^2=1$.
Its inverse $z^{-1}$ is the value of this cocharacter at $-1$. The
calculation uses the full lifts, including any allowed type D
representatives outside the identity component.

Two invariance checks allow use of `weylInversions`.

* `conditionalEpsilonValue_eq_of_equiv` gives equality of the epsilon
  factors for the transported and original Weil–Deligne pairs. The
  equivalences are supplied on individual weights.
* On the signed labels, the test of the positive representative in
  `ClassicalPinned.shape` is equivalent to membership in the union of
  the positive absolute coroots and their negatives. Indeed a positive
  label has strictly positive height since it is a positive coroot or
  a sum of two positive coroots. The diagram preserves positivity. This
  excludes the wrong sign of a positive coroot. The absolute union is
  invariant by the signed action and its inverse. Membership in the
  signed labels after the first step follows from the folded path.
  Thus the rank-one shape and hence its lambda constant are unchanged.

The inversion theorem gives the multiplier $1$ at the identity and
identifies the three path products with the individual multipliers for
$a,b,ba$. The parameter on the chosen path has the same splitting and
Weil–Deligne pairs as `ArthurLifts`. Thus the first equality in `values`
identifies these multipliers with $\kappa(a),\kappa(b),\kappa(ba)$.
The torus also agrees, so `central` gives the central character comparison
required by `padicClassical`. That theorem gives the remaining equality
in `ArthurLiftLaw`. With $Q_d=t_d^{-1}Dt_d$ and $L(t)f(g)=f(t^{-1}g)$,
the two translations on the right act along $Q_{ba}\to Q_b\to D$ in
\[
  \kappa(ba)L(t_{ba})
   = \operatorname{cast}\circ \kappa(b)L(t_b)\circ \kappa(a)L(t_a).
\]
The cast identifies $b(a\pi)$ with $(ba)\pi$ by the identity on vectors.
