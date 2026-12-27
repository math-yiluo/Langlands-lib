# Perturbation estimate for the invariant recursion

`InvariantEstimateLaws` gives the inductive step in Mœglin–Waldspurger, volume 1, II.1.7(2)–(3), p. 198, using II.1.5(1) and II.1.6, pp. 194–198. The exponent $s>0$ is fixed before choosing the point and the test. The approach is to $1$ off the root walls of the perturbation chart. The scale $r(t)$ tends to zero.

Let $d$ be carried by the orbit of $p$ and normalized so its noninvariant row is `modifiedValue`. Assume `PerturbedRows.Compatible`. Write $W(f,t)$ for `correctedSum` on the measured perturbations with the modified family. In the notation of `InvariantEstimate`, assume power estimates with factor $r(t)^s$ for

* the difference between `modifiedValue` and $W(f,t)$ on each compact test,
* the difference between $I_M^{Y_k}(d,x)$ and $P_k(x,t)$ for each proper $Y_k$ and each compact quotient class $x$.

Then for each $f$, eventually

$$ P(f,t)=W(f,t)-\sum_k P_k(x_k(f),t). $$

There is a constant $C>0$ such that eventually

$$ |I_M^G(d,[f])-P(f,t)|\le C r(t)^s. $$

In particular $P(f,t)$ tends to $I_M^G(d,[f])$. The conclusion preserves any common input exponent. Existence of a uniform input exponent for the family of groups and compatibility of the nested charts remain hypotheses of this step.
