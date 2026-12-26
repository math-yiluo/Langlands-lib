# Signed orbital sums in a semisimple geometric class

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§5.1–6 and 9.1–2, (9.6.4)–(9.6.5), uses the product of the local signs of the connected centralizers as the orbital weight. `SignedRegroupingStatement` gives the contribution in one geometric class with the sum over characters on the outside.

`FiniteSigns` means that, for every adelic point in the class, only finitely many finite places have sign different from one. `classSign` takes the finite-place product and the infinite-place product at a chosen representative. Under `FiniteSigns`, `HasClassSign` holds precisely for this value and specifies the product at every representative. The product on a localized rational class is one independently of the general finiteness hypothesis. For a torus reference centralizer the finiteness hypothesis and triviality of every sign product both follow.

Let $O(a)$ be the quotient orbital integral at a representative of the adelic class $a$ and $R(c)$ its value on the diagonal representative of the rational class $c$. For the obstruction $\omega_a$ pulled back to the finite parameter group, `kappaOrbitalSum` is

$$
O^\kappa=\sum_a \omega_a(\kappa) e(a) O(a).
$$

For an elliptic reference centralizer $H$, the weighted regrouping gives

$$
\tau_1(H)\sum_c R(c)=\tau_1(G)\sum_\kappa O^\kappa.
$$

Here the statement retains the simply connected and reductive hypotheses, the component comparison and the duality inputs of `SemisimpleRegroupingStatement`. It assumes `FiniteSigns`, conjugation-compatible centralizer measures, integrability of the orbit functions and finite support of $O$. It concludes finiteness of the parameter group, finite support of $R$ and of the joint summand, and the displayed equality with the obstruction and sign characterized on all representatives. The sums are finite by these support assertions.
