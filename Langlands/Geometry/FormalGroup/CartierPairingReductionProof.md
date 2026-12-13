# Proof of the reduction to an injective comparison

`pairingReduction` proves `PairingReductionStatement`. Write $W=W(k)$, $L=\operatorname{Frac}(W)$, and let $e:C\simeq L/W$ be the supplied coefficient isomorphism for eventually zero field covectors. As in Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III, §§5.2–5.3, pp. 155–160, the dual operator $F$ uses $V$ in the argument and Frobenius on the coefficient, and the dual $V$ uses $F$ and inverse Frobenius.

Pullback is additive on morphisms, so the equation $p^n\mathrm{id}_T=0$ gives $p^nM(T)=0$. This proves torsion since $p$ is nonzero in $W$. By finite length, $M(T)$ is finitely generated. The assumed torsion embedding gives
$$
\ell M(T^D)\le \ell M(T)\le \ell\operatorname{Hom}_W(M(T),L/W)
 = \ell D(T) = \ell\operatorname{im}(b_T).
$$
The last two equalities use postcomposition with $e$ and the injectivity of $b_T$. A proper submodule of the finite length module $M(T^D)$ has strictly smaller length. Thus $b_T$ is surjective.

Invert $b_T$ and postcompose with $e$. Writing $y=b_T(u)$ reduces naturality to that of $b$ and reduces both adjunctions to coefficient identities. For the inverse twist, if $e(a)=[z]$, apply coefficient Frobenius to compare $F_C^{-1}a$ with $e^{-1}([\sigma^{-1}z])$. Both images under $eF_C$ are $[z]$, so injectivity gives equality. This argument works for each fraction representative $z$.
