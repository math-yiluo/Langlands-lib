# Integral root lifts over the unramified splitting field

Let \(K\) be the separable closure of the local field \(F\), and let
\(\pi\) be the unramified quotient used for the pinned Levi. Write \(A\)
for its toral model. The subgroup `A.fixedIntegral` consists of the
integral points of the split model over \(K\) whose images as coefficient
points of the original Levi are fixed by every \(\sigma\in\ker\pi\).

For an integral pinning, `exists_fixedLift` gives a lift of **each** root
in this subgroup. Its normalizing point transports a simple root and its
coroot to the specified root and coroot. In particular its membership
supplies the integrality hypothesis of `upper_integral_iff` in
`ToralRootIntegrality` for the root maps with all scaling coefficients
equal to one.

To see this, identify the character lattice by the Levi chart. The action
of \(\ker\pi\) fixes every character and hence every root index. The
coefficient transport formulas of `KostantLiftGalois` therefore carry
each simple positive and negative root point at \(s\) to the same root
point at \(\sigma s\). This uses the comparison of rational sections
with coefficient points in `KostantBinaryAction`. In the expression
\(x_{-a}(-1)x_a(1)x_{-a}(-1)\) all parameters are fixed.
`IntegralPinnedWeyl` gives integrality of this representative from
primitivity of the simple vector. Reflection induction in
`IntegralReflectionTransport` now works inside `fixedIntegral`.

For any such lift and any choice of root maps with the indicated
coefficients, conjugating the two simple-root formulas by the fixed
normalizing point gives `upper_transport` and `lower_transport` on all
of \(K\). These are pointwise identities. Their application is to descend
the exceptional root coordinates after unramified splitting in the
order-two case of Halleck-Dubé, Lemma 16.21, pp. 159–160, the companion
to Lemma 16.20. The argument is derived from the pinned model and does
not evaluate the orbital integral.
