# The kernel on a torus

Let $T$ be a torus over a characteristic-zero nonarchimedean local field. `TorusTestStatement` asserts that every Lie algebra point is regular semisimple with half-discriminant and rational Weyl order both one. For each unitary additive character and each prescribed group Haar measure there is a [kernel](Analysis.md). Every kernel on the torus must satisfy

$$
 J_T(X,f)=\frac{a}{b(X)}f(X),\qquad
 \widehat i_T(X,Z)=\psi(B(X,Z)).
$$

The first formula uses any normalization of the group measures relative to the self-dual additive measures. The group and the centralizer coincide, so the quotient has one point with mass given by the ratio of the two Haar scales. This mass is constant along the torus by coherence. It occurs on both sides of the Cartan expansion and cancels, leaving the positive Fourier character as coefficient.

This is a specialization of the normalizations of J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46, and *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–154. The formulas are derived checks on those conventions.
