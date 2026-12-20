# Transport of the Jacobian along a Levi orbit

The condition `ParabolicChart.Jacobian p a` in `ParabolicIntegral` requires a positive scalar $a$, the commutator change of variables at every point in the Levi orbit of $p$, and constancy of the root factor on that orbit. `ParabolicChart.jacobian_of_map` reduces this to $a>0$ and the single measure identity at $p$ when the radical $U$ is locally compact and second countable.

## Changing the Haar measure

`change_haar` uses `Measure.isMulLeftInvariant_eq_smul` to express a second Haar measure as a scalar multiple of the first. Thus if a measurable self-map scales the first measure under pushforward, it scales the second by the same factor. For a topological group automorphism $e$ and continuous maps with $g\circ e=e\circ f$, apply this observation to $(e^{-1})_*\mu$ and $f$, then push forward by $e$. This proves `conjugate_scale`. The scalar in a given identity is unique by evaluating on a compact neighborhood of the identity, whose Haar measure is positive and finite. `scale_unique` applies this argument to factors written as reciprocals in the extended nonnegative reals.

## Changing the twisted point

Write $D_p$ for `P.adU p` and $i,j$ for the two Levi inclusions of the parabolic chart. For $m$ in the Levi group, let $q=m^{-1}p$ and $p'=qm$ using the twisted actions. The proof of `exists_adU_intertwiner` sets

$$e=D_q\circ D_p^{-1}.$$

By the restriction identity and `TwistedSpace.ad_left`, $e(u)$ has ambient value $i(m)^{-1}u i(m)$. Hence $i(m)e(u)=u i(m)$. The relation $j(p')=j(q)i(m)$ gives

$$j(p')e(u)=j(q)u i(m)=D_q(u)j(p').$$

The ambient left action at $j(p')$ is free, so $D_{p'}e=eD_p$. Inverting these automorphisms gives the same intertwining for the maps $u\mapsto D_p^{-1}(u^{-1})u$. By `conjugate_scale` both maps at $p'$ have the same respective scaling factors as at $p$. For $D_p$ the chart's modulus axiom identifies the factor with the reciprocal of the square of the root. Uniqueness of the factor and nonnegativity of the roots give equality of the roots themselves.
