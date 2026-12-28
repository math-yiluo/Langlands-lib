# An angular cocycle with prescribed sign at the Weil generator

This construction lifts a sign in the real torus calculation for the dual cochain of Mœglin–Waldspurger I.2.2–3, pp. 31–33. It uses the presentation of the real Weil group in `Weil.Archimedean` and the lattice model of the dual torus in `KWeilDual`.

Let $M$ denote the cocharacter lattice of the dual torus, written additively here, with conjugation $\tau$. For $m\in M$ set $u(z)=z/|z|$ on $\mathbb C^\times$. The function `Characters.weilLift` takes the values

$$ k_m(z)=(m-\tau m)(u(z)),\qquad k_m(zj)=k_m(z)\,m(-1). $$

`angularPoint` evaluates a cocharacter on $u(z)$ by taking an integral power in each dual coordinate. This is continuous. The parity map of the Weil group is continuous with discrete target, giving continuity of every coordinate of $k_m$. The character $k_m$ on the complex subgroup takes conjugation to the action of $j$, since $u(\bar z)=u(z)^{-1}$. Also $k_m(-1)=m(-1)\,\tau(m)(-1)$. These two identities account for $jz=\bar z j$ and $j^2=-1$ respectively. `weilLift_cocycle` checks the crossed homomorphism law in the four parity cases. The sign and angular exponent are linked by this law.
