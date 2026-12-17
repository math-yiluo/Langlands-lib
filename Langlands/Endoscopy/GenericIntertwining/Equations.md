# From a local coefficient to a Whittaker equation

Let $w$ lift a Weyl element taking the Levi of $P$ to that of $P'$.
For $R:I_P(\pi)\to I_{P'}(w\pi)$ and Whittaker functionals of the same
character, `Lift.WhittakerEquation` is the equality of linear forms

$$\Omega(w\pi)\circ R=\Omega(\pi).$$

This is the ordinary branch with $P'=P$ and the twisted GL equation with
$P'=\theta(P)$. In the full even orthogonal group for determinant $-1$,
`Lift.ExceptionalEquation` instead has $P'=P$ and reads

$$\Omega(w\pi)\circ R=\Omega(\epsilon\pi)\circ L(\epsilon).$$

Here $L(\epsilon)$ is the actual left translation of `Models`, with target
induced from $\epsilon P\epsilon^{-1}$. The definitions express the
equalities themselves. The choice of branch, the irreducible generic
tempered inducing data, the stabilizer condition $w\pi\simeq\pi$ or
$w\pi\simeq\pi\circ\theta$, and the specified operators and functionals
in the source are essential when applying them to Theorem 1.8.1.

## Conditional specialization

Write $\Lambda_z$ for the right hand side on the line $\pi_z$ and
$B_z=\Omega(w\pi_z)\circ J_z$. `Lift.Comparison` requires the equation
$C(z)B_z=\Lambda_z$ in a punctured neighborhood of some $s$ in the
continuation region, meromorphicity of $C$ and of evaluations of $B_z$
on flat sections, and $J_z=r(z)R_z$ in a punctured neighborhood of zero.
It also requires continuity at zero of the evaluations of
$\Omega(w\pi_z)\circ R_z$ on flat sections.

For each flat section on which the source is analytic, `Comparison.eval`
propagates the scalar identity to a punctured neighborhood of zero by
`LocalCoefficientGerm.continueOn`. Then `specialize_one` gives the desired
equality at zero from the separate hypothesis $C(z)r(z)\to1$. No value
of either scalar factor or of $J$ at zero is used.

`Comparison.whittaker` takes flat lifts through each section from the source
Jacquet continuation, yielding equality on the entire induction.
`Comparison.exceptional` first lifts $L(\epsilon)f_0$ in the conjugate
model and transports the family back using $L(\epsilon)^{-1}$. Since
$\epsilon\in K$, evaluating the conjugate family at $\epsilon k$ proves
flatness for every $k\in K$. Its Jacquet continuation supplies the required
analyticity on this family. Neither argument uses uniqueness of Whittaker
functionals for a disconnected group.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.7 pp. 24–25, Theorem 1.8.1 p. 27, §2.1 pp. 36–38, in particular Lemma
2.1.4 and Proposition 2.1.7. The results isolate the last specialization on
one line. Proving the hypotheses for the pinned lifts, the integrals with
the prescribed measures and the Artin factors is separate from this step.
