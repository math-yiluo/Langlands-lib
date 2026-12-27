# Real compact weighted orbital integrals on tests

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.13 (1), printed p. 1083, and (3), p. 1084. For the weighted input see vol. 1, V.1.3, pp. 474–475. The convention for passing from a point and a centralizer measure to a distribution is in I.2.4, p. 34, and II.1.5, p. 196, after (3).

Fix a real twisted Levi in a chart with twist $\tau$ and a model space $W$ for its manifold. `WeightedAmbient` records an ambient real group scheme, twist, Levi chart and `RealJData`, together with a character, a Haar measure $dg$, and a linear identification of the test module with smooth compact tests having finite translates. For bi-finiteness use both left and right compact translations. The structure includes integrability of the Levi orbital forms. The ambient groups can vary over the finite order of Levis above the fixed one. In the geometric application the characters restrict to the same Levi character and the `Tests` use regular twisted integrals. The formal support argument needs equality of the resulting Levi orbital spans and works with any ambient quotient maps.

`WeightedAmbient.form` is the raw Levi quotient integral $O_t$ on smooth compact tests for an orbital datum $t$, with the neutral centralizer and restricted character. Write $p=t.\mathrm{point}$ and $a(p)=D^{\tilde M}(p)^{1/2}$. The factor `realDiscriminantRoot` uses the moving determinant of the semisimple part of the twisted adjoint operator on the Levi. `WeightedAmbient.generator` is the normalized distribution $a(p)O_t$. The factor is nonzero, so these distributions and the raw forms span the same $D_{orb}$. `Evaluates` characterizes a linear pairing $P$ by

$$P((a(p)O_t)\otimes dm_t^*)(f\otimes dg)=J^G_M(p,dg,dh_t,f),$$

where $dm_t$ is the Levi measure of $t$, $dh_t$ its centralizer measure and $dm_t^*$ the vector dual to $dm_t$. The right hand side is `WeightedReal.weightedJ`, the limit of the modified weighted sum along regular displacements. `RealCompactIntegralStatement` first gives existence and uniqueness under `WeightedAmbient.Regular`, namely continuity of the character, locally closed twisted orbits, transport and finite index of the neutral centralizers, and `ElementLaws` for this limit.

Thus the value on the raw form used in `WeightedReal.RealOrbitalPairing` must be divided by $a(p)$. As a normalization check, take $M=G$ with matching Haar coordinates, where the elementwise integral has unit weight. On the normalized generator one obtains $a(p)O_t(f)$, exactly the distribution evaluated at $f$. For example, in untwisted $\mathrm{SL}_2(\mathbb R)$ at $\operatorname{diag}(2,1/2)$ the moving eigenvalues are $4,1/4$ and the factor is $\sqrt{|(1-4)(1-1/4)|}=3/2$. The diagonal gives $(3/2)O_t(f)$ with no second factor. This check uses the diagonal element formula and is separate from the formal propagation implication.

Choose one Levi Haar measure $dm$. Identify a common submodule $S$ with the span above at every ambient Levi by equality as submodules of the dual of the same test space. `WeightedAmbient.J` evaluates the unique pairing on $\delta\otimes dm^*$ and the realized test tensored with the chosen ambient $dg$. The input to `J` witnessing unique existence is a proposition. The construction uses no choice of extra weighted values.

`realCompactIntegral` uses the triangular array of compact constant terms `C.cφ` in the subtraction of `rationalTheta`. For $\delta\in S$ the formula is

$$ {}^c I_M^G(\delta,f)=J_M^G(\delta,f)-\sum_{M\le L<G}{}^c I_M^L(\delta,s_L({}^c\phi_L^G f)),$$

where $s_L$ is the linear section `CompactSystem.representative`. Once the lower terms factor through orbital classes the sections can be omitted as in (1). Linearity in $f$ is built into the map. The statement gives linearity in $\delta$ as well.

`HasRealOrbitalBound` means vanishing for all distributions whose `orbitalTestSupport` misses $\{y^{-1}p\tau(y):p\in C,\ y\in M(\mathbb R)\}$ for a compact $C$. If each weighted input $J_M^G(\cdot,f)$ has this bound, then so does each compact integral, with the compact set allowed to depend on $f$. This proves the support implication for (3) before quotient descent. Neither descent (2) nor the support bound on the original weighted integrals is asserted here.
