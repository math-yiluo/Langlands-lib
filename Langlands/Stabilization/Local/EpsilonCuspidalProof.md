# Cancellation of descent terms

`Epsilon.epsilonCuspidal` proves `EpsilonCuspidalStatement`, the final
geometric argument of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.4.4, p. 977. The endoscopic induction laws,
the descent geometry laws and orbital separation remain hypotheses, as in
the statement.

First, `ProperDescent.proper_of_ne_zero` uses `DescentGeometryLaws`.
A nonzero $d_R^G(M,L)$ implies
$\mathfrak a_M+\mathfrak a_L=\mathfrak a_R$. If
$\mathfrak a_L=\mathfrak a_G$, the left side is $\mathfrak a_M$, since
$\mathfrak a_G\le\mathfrak a_M$, contrary to the strict inclusion
$\mathfrak a_M<\mathfrak a_R$ for the proper Levi $R$.

For a geometric distribution $\tau$ on $R$, the spanning input places it
in the transfer image. `ProperDescent.induced` applies
`EndoscopicInductionLaws`, which puts the induced distribution in the
transfer image for $M$ and computes the endoscopic descent sum there. The
identification `computes` on that image allows direct comparison with the
ordinary descent formula `ordinary`, term by term. For a zero coefficient
both summands vanish. For a nonzero coefficient the previous lemma gives
$\mathfrak a_L\ne\mathfrak a_G$, so the lower comparison applies and the
two summands are equal.

Induction preserves geometric distributions by hypothesis, so the
geometric identity in `Realizes` evaluates the defect class on the induced
distribution as the difference just proved zero. Now take a regular orbital
evaluation on $R$. The private lemma `eval_mem_supportedOn` of the module
shows that it is a geometric distribution: it annihilates every test that
vanishes near the class of its parameter. Adjunction gives vanishing of
each orbital value of the almost compact constant term of $\epsilon(f)$,
and separation in the almost compact orbital quotient of $R$ gives
$C\circ\epsilon=0$.
