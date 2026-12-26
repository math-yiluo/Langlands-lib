# Descent of the induced operator

`liftInductionDescent` proves `LiftInductionDescentStatement`, the left
Levi case of the normalizer relation in Waldspurger §2.8 (2) and its
consequence for the extension in §2.9. The proof uses the actual section
model of `InductionTransport`.

First consider a transport from $P$ to $Q$ over $\theta$, with fibre
isometry $A$, Hilbert space operator $U$ and positive normalizing constant
$c$. Suppose $a$ belongs to the inducing subgroup of $Q$ and acts on the
inducing space by $rL$ with $r>0$ and $L$ unitary. For the automorphism
$\operatorname{Int}(a)\theta$ use $LA$ on the fibres. To check
intertwining, multiply both sides by $r$ and use the old relation for
$a^{-1}ta$ when $t=a\theta(s)a^{-1}$. The new transport is $\pi_Q(a)U$.
Indeed if $D$ is the output section before normalization, the new output
section is $D'(y)=r^{-1}D(a^{-1}y)$. Its value at $a\theta(x)a^{-1}$ is
$r^{-1}D(\theta(x)a^{-1})=L D(\theta(x))$ by right covariance. The
positive factor $cr$ then gives the required identity after embedding
sections in the Hilbert space. Unitarity of the translated operator uses
the imaginary parameter for $Q$.

For $a=m$ in the Levi, split $m$ into its zero Levi and split components.
Write $\sigma$ for the unitary representation of the lift on its Levi.
The split scalar hypothesis gives $L=\sigma(m)$, which is
`NormalizerLift.leviIsometry`, and leaves the positive factor
$r=\exp(\rho_Q(H_Q(m)))$. The previous calculation applies by
`TwistedSpace.ad_left`. The fixed ordinary intertwiner $J$ carries
$\pi_Q(m)$ to $\pi_P(m)$, so the new operator is $\pi_P(m)T$.
`NormalizerLift.IsInduced.unique` identifies every induced operator for
the translated lift with this one. Writing any point as $g(m\delta)$
proves equality of the extensions by the group law. In the definition of
conjugacy we take the identity group element, identity isometries and
left multiplier $m$.
