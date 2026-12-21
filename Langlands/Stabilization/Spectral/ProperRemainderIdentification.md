# The proper part of the selected discrete sum

`ProperRemainderIdentificationStatement` compares the remainder of `ProperFamily.terms` with a double sum written directly on the induced spaces. The formula comes from Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`), with the Weyl factor explained below.

## Summands

Fix `R : ProperFamily D B κ` and `h : ProperInputs`. For a proper Levi index $M$ let $E_M$ be the selected span of `s.parts L V` for the normalized induced right action $\rho_P$ twisted by `B.ξ`. This uses the same infinitesimal character $\nu$ and away Hecke data $c^V$ as `NormalizedDiscrete.selected`. Write $C_E$ for orthogonal compression to $E$. With $u=d\theta$ the chosen representative of a regular class, `ProperFamily.contribution` is
\[
 \frac{\operatorname{operatorTrace}\!\left(
 C_{E_M}\big(\rho_P(f_p)\,J_{M,u}\,T_{M,u}\big)\right)}
 {w(M)\,|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|}.
\]
Here $\rho_P(f_p)$ integrates the twisted action against `Measure.haar`. For $f$ integrable and $p$ in the fixed height coordinates, `Datum.test_apply` gives
\[
 f_p(g)=\operatorname{centralDeterminant}(\theta_{\mathfrak a})^{-1}
 \,\mathbf e(-\langle H(ga\theta),p\rangle)\,f(g),
 \qquad H(ga\theta)=\operatorname{project}(H_G(a)+H_G(g)).
\]
The central factor occurs once, in the test. The determinant in `mwWeight` is a separate one on the Levi height space modulo the full group heights.

`ProperFamily.Realizes` requires the isometries $T$ to implement $\gamma_\omega$ for $\gamma=a\theta$ on the chosen section models. Evaluation at $g$ gives $\omega(y)\phi(y)$ with $y=\theta^{-1}(d^{-1}ga)$. `ProperFamily.Standard` requires the bounded return maps $J$ to satisfy `IsStandardAtZero` for $M_{P\mid u.P}(0)$. Compression follows the full composition.

## Indexing and Weyl factor

`ProperFamily.mwSum` sums first within each rational Levi conjugacy class over the regular twisted normalizer classes modulo $M(F)$, then over the proper Levi indices. Both index types carry `Fintype` instances. The order $w(M)=|N_{G(F)}(M)/M(F)|$ enters reciprocally, correcting the multiplier printed on p. 1205. In the ordinary case Arthur, *The Endoscopic Classification of Representations*, §3.1, (3.1.1), p. 124 (`arthur-2013-endoscopic-classification`), uses $|W_0^M|/|W_0^G|$ per semistandard Levi. Multiplication by the orbit size gives $1/w(M)$ per conjugacy class. `LeviWeylCount` and `ProperCoefficient` describe the counting and coefficient comparisons.

## Scope of the identity

The statement assumes `ProperCoefficientStatement` and `StandardAtZeroStatement` in addition to the four propositions in `ProperInputs`. It asserts MW regularity of each chosen representative and verifies the two operator conditions for the assembled terms. For **every** $T,J$ satisfying these conditions on the fixed models it identifies `ProperTerms.remainder` at `B.test f` and $p$ with `mwSum`. This independence concerns the operators on the specified realizations and parabolics.

`operatorTrace` is the diagonal sum in a chosen Hilbert basis. The equality concerns these sums and makes no finite-dimensionality assumption on $E_M$. Their basis-independent trace interpretation requires trace-class results separately. The statement makes no assertion about domination or interchange with a Fourier integral.
