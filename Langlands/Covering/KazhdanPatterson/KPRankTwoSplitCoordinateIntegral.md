# Integrating in split coordinates

For `SplitCoordinates` with homeomorphism $e$, `pull` sends a continuous
compactly supported test $f$ on the quotient to $g=f\circ e^{-1}$.
Suppose the quotient measure $\nu$ is regular and right invariant, and
integration of functions of the degree alone gives $c$ times their
Lebesgue integral. With Haar probability $\mu$ on the compact group $A$,
`integral_pull` proves
$$
 \int f\,d\nu=c\int_{\mathbb R}\int_A g(t,a)\,d\mu(a)\,dt.
$$

Write $e(z)=(D(z),k(z))$. For each $a\in A$ lift $(0,a)$ to the original
group and use right invariance to replace $f(z)$ by $g(D(z),k(z)a)$.
The integral of its absolute value is independent of $a$, so one can
average over $a$ and exchange the two integrals. Haar invariance removes
$k(z)$, leaving an integrable function of the degree by Fubini for the
compactly supported $g$. Applying the marginal identity gives the formula.
