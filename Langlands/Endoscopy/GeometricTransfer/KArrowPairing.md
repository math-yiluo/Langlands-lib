# The real torus complex pairing with a continuous Weil cocycle

`RealPhase.Arrow.pairing` constructs a pairing for an equivariant homomorphism $p:N\to M$ between finite free character groups. This coordinate formula is motivated by Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Appendix A.3, pp. 129–135, and the joint term of Mœglin–Waldspurger I.2.3. This module proves the pairing laws directly. The comparison of the geometric representative with the chain formulas in Appendix A.3 is separate.

Take the integral forms $l,t$ and the square root $v$ of the second geometric point from `Arrow.Logs`. For a Weil cycle $(c,d)$ with restriction $c_0$ to the complex units, `Logs.eval` gives
$$d(l)c(j)(t) E(c_0,v),$$
where $E$ is `contract`. The last term retains the complex-unit contribution for a continuous cocycle.

Changing the first logarithm by $k$ contributes two inverse factors by `Arrow.differential`. Changing the second by $h$ contributes $c_0(-1)(h)$ to $c(j)(t)$ by `Arrow.norm` and the same sign to $E(c_0,v)$ by `contract_change`. Their product is one. Hence `value_eq` allows evaluation with any logarithms on cycles.

Adding logarithms and multiplying the restricted homomorphisms prove multiplicativity on each side. For a geometric boundary, choose logarithms for which both forms vanish and $v$ is a restriction. The contraction then equals one by `contract_restriction`. A dual boundary preserves $c_0$, and its other terms cancel by $l\circ p=t-t\circ\tau_N$. This proves invariance under both changes of representative. `value` is extended by one outside pairs of cycles.
