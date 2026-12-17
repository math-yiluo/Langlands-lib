# The SL₂ coefficient on test sections

`Langlands.Endoscopy.SL2.TestSectionStatement` states the test calculation
of AGIKMS v3, §2.7, Proposition 2.7.3, pp. 58–59, with the recovery formula
of Lemma 2.7.1. Work over a p-adic field with unitary $\chi$, a character
$\psi$ with self-dual measure $db$, and $0<\Re s<1$. Take $\phi$ Schwartz–Bruhat
with $\widehat\phi$ supported away from zero. Write $u(b)=\widetilde w^{-1}n(b)$,
$f=f_\phi$ for the chart test, and $\gamma=\gamma(s,\chi,\psi)$ for the
ordinary Tate factor with this measure.

The assertion includes membership in normalized smooth induction, $\gamma\ne0$,
absolute convergence of the inner integral at every $u(b)$ and of each outer
Jacquet integral, and the identities

$$
(Jf)(u(b))=\chi(-1)Z(1-s,\chi^{-1},\widehat{\phi_b})/\gamma,
\qquad \gamma\Omega(Jf)=\Omega(f)=\widehat\phi(-1).
$$

Here $\phi_b(x)=\phi(x+b)$. The positive Fourier kernel and the negative
Whittaker phase $\psi(-b)$ force evaluation at $-1$. In the recovery formula
the factor $\chi(-1)^{-1}|-1|^{-s}$ cancels $\chi(-1)$ from inversion on
the chart. `unitTest` has Fourier transform the indicator of integral units,
so its source integral is one and the target integral is nonzero. The
statement includes uniqueness among scalars working for every such test.
It concerns iterated integrals and asserts no absolute convergence on the
product space. This file contains the statement only.
