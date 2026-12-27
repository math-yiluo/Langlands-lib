# Integral forms and square roots for a general real differential

This module extends the calculation of `KLogForms` to arbitrary equivariant homomorphisms $p:N\to M$ and computes the square roots needed for the complex-unit term of a real pairing. The motivation is the joint term of Mœglin–Waldspurger I.2.3.

For a geometric cycle let $a$ be its cocycle at conjugation and $b$ its point on $N$. The two equations are $a\sigma a=1$ and $a\circ p=b^{-1}\sigma b$. Choose additive logarithms $f,g$ of their phases in turns. They exist for free character groups. Applying the phase map to the two equations shows that
$$l=f-f\circ\tau_M,\qquad t=f\circ p+g+g\circ\tau_N$$
are integral. These are the forms stored in `Arrow.Logs`. They satisfy $l\circ\tau_M=-l$ and $l\circ p=t-t\circ\tau_N$ by equivariance and involutivity.

The associated points $u,v$ from `halfPoint` square to $a,b$. Conjugation negates a logarithm of the phase. Applying the polar lift to the two equations, with the logarithms carried along, therefore gives
$$u\sigma u=(-1)^l,\qquad (u\circ p)v/(\sigma v)=(-1)^t.$$
These are `u_norm` and `v_relation`.

Logarithms add under products. Changing them by integral forms $k,h$ adds $k-k\circ\tau_M$ to $l$ and $k\circ p+h+h\circ\tau_N$ to $t$. `Logs.change` keeps track of the change of $g$ as well. On a boundary coming from a point with phase logarithm $r$, take $f=-r-r\circ\tau_M$ and $g=r\circ p$. Both integral forms vanish, and the second logarithm comes by restriction.
