# Stable classes under adjoint conjugacy

`adjointClasses` proves `AdjointClassesStatement`. Over a field of
characteristic zero, two rational subsets related by `AdjointConjugate`
meet exactly the same semisimple stable classes. Over a number field this
gives invariance of the outside level test with fixed parameter coordinates.

## From a geometric lift to a stable transporter

Suppose the lift $g$ sends the rational point $p$ to the rational point
$q$ over the algebraic closure, so that $g^{-1}p\theta(g)=q$.
`semisimple_of_conj` transports a Borel pair preserved by the twisted
adjoint of $p$ along $\operatorname{Int}(g)^{-1}$. The lemmas
`IsBorelSubgroup.comp_iso` and `IsMaximalTorus.comp_iso` preserve the
two subgroup properties, and the inclusion of the torus into the Borel
is unchanged. The identity `adjointAt_conj` and compatibility of inner
automorphisms with base change give the two intertwining equations for
the pair at $q$.

`endpoint_eq` converts the transport equation to geometric point
coordinates. Since both endpoints are rational, $\sigma(g)$ has the same
endpoints as $g$. Put $z=g\sigma(g)^{-1}$. Solving both equations for
the twisted factors gives the calculation in `fixed_boundary`,
$$
\theta(z)=(p^{-1}gq)(p^{-1}\sigma(g)q)^{-1}=p^{-1}zp=z.
$$
The last step uses the centrality required by `AdjointConjugate`.
`InnerFormCochain.isCentralPoint_of_commute` gives centrality in the
scheme-theoretic centre, and `Centralizer.twistedCenter_le_stable` puts
$z$ in the stable centralizer at $p$. Thus $g$ is a stable transporter.

## Classes and levels

By `stableConjugacy`, stable conjugacy is an equivalence relation,
so the two orbit sets agree.
The image equality of the extended subsets gives representatives in both
directions. In the reverse direction semisimplicity is transported by
$g^{-1}$, and the stable class is still compared using $g$. The resulting
equality of `classesMeeting` at each omitted place lets us replace the
local representative without changing its image under `chi`. The unit
and reduction tests form the common conjunct `Outside.Good`. This proves
the equivalence of `Outside.GoodLevel` and `Outside.GoodAt`.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.2 (4), p. 789, use the condition
$S(\mathcal X,\tilde K)\subseteq V$ of VII.1.9, p. 767. In the presence
of (nr1) and (nr2), VII.1.6 (i)–(ii), p. 761, expresses (nr3) and (nr4)
by the existence of a stable class with the prescribed parameter meeting
the hyperspecial space. `GoodLevel` already uses this formulation. The
proof compares this test alone.
