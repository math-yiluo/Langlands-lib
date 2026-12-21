# Evaluating vector-valued logarithmic germs

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, printed p. 565, introduce the notation $\zeta(H)$
by lifting a tensor before evaluation. This module treats the paragraph
before the proposition, using `LogGerms` for V.6.1. Write $F$ for the space
of logarithmic functions, $F_0$ for `weakKernel`, $V=F/F_0$ and $U$ for the
regular set of the projected forms.

## Coefficients and lifts

For the application on p. 565 the coefficient space is
\[
 D=\operatorname{Ind}^{\tilde G}_{\tilde M}
   \bigl(D_{\mathrm{orb}}(\mathcal O)\otimes
         \operatorname{Mes}(M(\mathbb R))^*\bigr).
\]
The displayed lift in the text switches to $\mathcal O^{\tilde G}$ and
$G(\mathbb R)$ inside induction. The coefficient space before the lift and
after evaluation is the same $D$ above. Accordingly the lift here changes only
the first tensor factor. The statement works for any complex vector space
$D$ and leaves all measure factors in it. It involves no choice of Haar measure
or definition of induction.

`toTensorGerm` is the quotient map tensored with the identity of $D$,
\[
       F\otimes_{\mathbb C}D\longrightarrow V\otimes_{\mathbb C}D.
\]
`evalLift` at $H\in U$ is the linear map on the source sending $v\otimes d$
to $v(H)d$. `weakVectorErrors` is the space of finite linear combinations of
$H\mapsto w(H)d$ with $w\in F_0$ and $d\in D$. This expresses weak decay
in the finite-dimensional span of the coefficients without choosing a norm
on a space of distributions.

## Independence of representatives

`GermEvaluationStatement` asserts surjectivity of `toTensorGerm`. If two
lifts $z,z'$ have the same image, their evaluations differ by an element of
`weakVectorErrors`. The scalar conclusion is given for all complex linear
maps $L:D\to F$. The two functions
\[
 H\mapsto L(\operatorname{evalLift}_H(z))(H),\qquad
 H\mapsto L(\operatorname{evalLift}_H(z'))(H)
\]
are weakly equivalent in the sense of V.6.1. Constant functions as values
of $L$ give the usual scalar tests. The allowance for logarithmic values
follows from preservation of weak decay under logarithmic multiplication
on p. 565. The result concerns evaluation of lifts alone and makes no claim
of pointwise evaluation on the quotient or existence of the approximation
maps $\xi$.
