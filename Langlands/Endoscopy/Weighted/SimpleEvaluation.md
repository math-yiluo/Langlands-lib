# Parameters at simple intersections

Let $S$ be the endoscopic Levi roots in a root induction $E$ with actions
through $\Gamma$. Suppose the local Galois action at an auxiliary field $K$
factors through an unramified quotient onto $\Delta$ and a homomorphism
$f\colon\Delta\to\Gamma$. A `RootInduction.SimpleEvaluation` consists of
integral values of the basic invariants over the separable closure of $K$.
The resulting quotient point must be rational for the pulled back action
and the reduced discriminant must have order at most one.

`SimpleEvaluation.parameter` gives the unique regular parameter representing
these data when the coefficient field is finite, its embedding factors
through $K$, and the ambient Weyl order is invertible in the separable
closure. The parameter is integral. This construction gives the local
meaning of the invariant coordinates in the simple intersection cases of
Halleck-Dubé, §16.4, Lemmas 16.20–16.22 (pp. 158–165). It requires no
surjectivity of $f$.

The order bound forces the reduced discriminant to be nonzero, hence both
the endoscopic and the ambient discriminants are nonzero. The tame regular
fibre theorem gives a lift and identifies the fibre with a single Levi Weyl
orbit. The full product of roots proves ambient regularity of every lift.
Galois compatibility of the evaluation fixes the orbit. To prove integrality,
`lift_integral` compares the generators with their values at zero at depth
zero. The polynomial jet criterion gives the same bound for all invariant
functions. Integrality then passes from the origin to the lift by the
invariant integrality criterion. `eq_parameter` gives uniqueness even among
regular parameters for which integrality has yet to be deduced.
