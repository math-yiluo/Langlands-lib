# Integral factors of a rational Hermitian twist

Let $B$ be a finite dimensional simple rational algebra with involution
$\sigma$ of the second kind. Let $a$ be a symmetric unit and $\Lambda$ a
subring with finitely generated additive group spanning $B$ over the
rationals. `exists_integralFrameFactor` produces a finite set $S$ of
exceptional places. For each finite $T\supseteq S$ there is a unit $w$ of
the finite adelic algebra satisfying `IsIntegralFrameFactor`. Both $w$
and $w^{-1}$ belong to `finiteAdelicOrder Λ`, and
\[
 (1-e_T)\,\sigma(w)w=(1-e_T)(1\otimes a),
\]
where $e_T$ is `framePlaceProjector T` and the involution is extended
to the finite adeles.

This is an adelic consequence of `eventually_exists_integralTwistFactor`.
Take the exceptional places for that result as $S$. Choose integral
local factors with integral inverses outside $T$, and take the identity
on $T$. The order basis criterion `mem_localCompletedOrder` gives the
coordinate integrality needed by `unitsOfCoordinates` for the factors
and their inverses. The local criterion `mem_finiteAdelicOrder_iff_local`
then gives both global inclusions. Finally use `ext_evalTensor` and
`changeCoefficients_involution` to check the displayed equality at each
place. The projection kills both sides on $T$, and the chosen factors
give the equality everywhere else.
