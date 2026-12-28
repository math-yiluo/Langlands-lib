# The character integral on the twisting fibre

`TraceProjectionStatement` formulates the distribution identity in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4(1), p. 328, with the twisting operator fixed by the ambient action.

Use the rational coordinates `TwistExtension` with `Untwists`, so $q:H\to D$ is onto, $i$ identifies $G$ with its kernel, and $j(g)=i(g)t$ parametrizes the twisting fibre over $d=q(t)$. Assume the index of $q(Z(H))$ in $D$ is finite. The groups are second countable, locally compact, Hausdorff and totally disconnected, with $H$ nonarchimedean and $D$ abelian. The Haar measures satisfy `LevelVolume` for $(dg,dh,\mu)$ and `IsDualHaar` for $(\mu,\nu)$, with $dh$ also right invariant.

For any irreducible admissible complex representation $\rho$ of $H$, its restriction $\pi=\rho\circ i$ is admissible. Given a Schwartz–Bruhat test $f$ on $H$, the functions $R(g)=f(j(g))$ and $W_\kappa(h)=\kappa(q(h))f(h)$ are tests. The following integral is absolutely convergent and satisfies
$$
\int_{\widehat D} \operatorname{tr}(\rho(W_\kappa\,dh))\kappa(d)^{-1}\,d\nu(\kappa)
=\operatorname{tr}\big(\pi(R\,dg)\circ\rho(t)\big).
$$
Both traces use integrated operators of finite rank. This identity does not require a locally integrable function representing the character.

The normalization of $\rho(t)$ matters. In the extension written at the top of p. 328 the value at the base point is $c^{-1}\widetilde\pi(t)$. With that extension, the operator in the right hand side here is precisely $c^{-1}\widetilde\pi(t)$. Comparing to a twisted character defined using the original $\widetilde\pi(t)$ requires retaining this scalar.
