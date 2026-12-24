# Changing the lift by a left Levi translation

Waldspurger, *La formule des traces locale tordue*, §2.8 (2), p. 41,
gives the transformation law for the point operator. Section 2.9, p. 42,
extends it to the whole twisted space and discusses descent to a lifted
R-element. This construction enters Mœglin–Waldspurger IV.1.2, p. 429.
`LiftInductionDescentStatement` isolates the left Levi action in that law,
using the normalized induction and transport conventions of `LiftInduction`.

Write the lift as $(M,\sigma,A,\delta)$ and suppose $\sigma$ is unitary.
For $m\in M$, `NormalizerLift.leftLevi` keeps $M,\sigma$ and replaces
$(A,\delta)$ by $(\sigma(m)A,m\delta)$. The adjoint action at the new
point is conjugation by $m$ after the old adjoint action. In particular
this is again a lift. The two lifts are conjugate in the sense of
`NormalizerLift.Conjugate`.

Fix two parabolic pairs $P,Q$ with this Levi and exponents $\nu,\eta$.
Assume that $\eta$ is imaginary and that $\sigma$ acts on the split
exponentials for $Q$ by $\exp\eta$. Fix a unitary ordinary intertwiner
$J$ from the induction for $Q$ to that for $P$. If the point operator
$T$ is induced from the original lift with $J$, then
`TwistedIntertwiner.left` gives the induced operator $\pi_P(m)T$ at
$m\delta$ for the translated lift with the same $J$. Every such induced
operator equals this one, and its extension agrees pointwise with the
original extension on every vector. Indeed the factor $\pi_P(m)$ is
absorbed by the change of base point in $g\delta=(gm^{-1})(m\delta)$.

The left Levi action accounts for the change of representative in the
normalizer quotient when the reflection subgroup is trivial. The statement
does not compare different ordinary intertwiners or different parabolics.
