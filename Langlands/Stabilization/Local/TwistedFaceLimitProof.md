# Error estimate for compact subtraction at a point

[`twistedFaceLimit`](TwistedFaceLimitProof.lean) proves
[`TwistedFaceLimitStatement`](TwistedFaceLimit.md) under the implication
premise [`Weighted.ModifiedDistributionLaws`](Weighted/ModifiedDistributionStatement.md).
The power bounds on the faces in `FaceControl` have the form of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(3), pp. 187–189. The modified perturbation sum and its
estimate are those of II.1.5(1)–(3), pp. 194–196. The estimate after
recursive subtraction follows by combining this input with the compact
recursion of vol. 2, VIII.1.9(1), p. 954.

## The point integral

`split_estimate` applies the assumed laws with the correction `splitAt`.
The split identity gives both `PointPerturbation.Converges` and the equality
of `modifiedValue` with the limiting integral. This supplies the convergence
proof for `R.family` and lets us use the bound on the modified sum with
that family's point functional. Each test carries the ambient Haar line,
and the geometric input carries the dual Levi Haar line. The sum retains
the neutral centralizer quotient measure, the source character and the
square roots of the discriminants of the perturbed semisimple parts.

## Subtraction before the limit

Fix a point and a common filter along which each parameter approaches
one in the prescribed directions. The nonnegative function
\[
 E(t)=\sum_k |r_k(t_k)^{s_k}|
\]
tends to zero by `error_limit`, since each \(r_k\) tends to zero,
\(s_k>0\) and the set of levels is finite. The absolute value of each
power is bounded by \(E(t)\), so the point integral minus its perturbation
sum is \(O(E)\) at every level for each fixed test.

Write \(D_g(t,x)\) for the limiting compact row minus its approximation,
\(J_g\) for the limiting point functional and \(W_g\) for the modified
sum. Put \(f=u_g(x)\) for the chosen representative. Unfolding the
well-founded recursion in `approximate_eq` and subtracting it from the
identity of [`twistedRecursion`](TwistedRecursionProof.md) gives
\[
 D_g(t,x)=J_g(f)-W_g(t_g,f)
   -\sum_{k<g}D_k(t,{}^c\phi_k^g(f)).
\]
The representative need only have class \(x\). Each lower argument is
fixed independently of \(t\), so `error_row` proves \(D_g=O(E)\) by
well-founded induction, finite summation and subtraction. Extracting a
positive constant gives the eventual inequality with \(E\) itself since
\(E\ge 0\). The error tends to zero, and subtracting it from the constant
compact row gives convergence to that row for every choice of representatives.
