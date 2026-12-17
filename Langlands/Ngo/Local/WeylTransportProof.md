# Proof of transport for the Weyl condition

`weylTransport` proves [`WeylTransportStatement`](WeylTransport.md).
The pointed monodromy convention comes from Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §3.7, (3.7.3) on p. 47. The condition
being transported is the inertia containment of §3.9, proof of Proposition
3.9.2 on p. 53. The source is `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The transport calculation works over any field of values for $\kappa$.
It uses the reflection subgroup directly, without a saturation hypothesis.

`monodromy_translate` combines `HasFreeOrbit.comp` and `monodromy_comp`
from [the orbit monodromy proof](MonodromyProof.md).
For the right translate $x'=x\circ\rho(u)$, the equation defining
monodromy at $x$ gives

$$
\sigma x'=x\circ\rho(\pi_x(\sigma)u)
           =x'\circ\rho(u^{-1}\pi_x(\sigma)u).
$$

Conversely, if $g$ satisfies $\sigma x'=x'\circ\rho(g)$, evaluate at
$\rho(u^{-1})b$ for arbitrary $b$. Then $ugu^{-1}$ satisfies the defining
equation at $x$. The uniqueness in `HasFreeOrbit` identifies it with
$\pi_x(\sigma)$. This gives the free orbit property at $x'$ and the
formula for its monodromy.

`dualRootWeyl_transport` applies `map_dualRootWeyl` to the automorphism
of the Weyl group induced by conjugation by $a$. The reflection formula
for the weight equivalence shows that conjugation sends $s_i$ to
$s_{a(i)}$. The coweight map carries the coroot indexed by $a(i)$ back
to the one indexed by $i$, so $\kappa$ and $\kappa\circ a^*$ agree on
corresponding coroots. The resulting equality of reflection subgroups
is paired with equality of
the transported inertia images, which uses surjectivity of the automorphism
of inertia. Since conjugation is injective, these equalities give the
equivalence of the two containments in `inertia_le_transport`.

Finally take $a=u^{-1}$ and the identity on the Galois group. The formula
of `monodromy_translate` supplies the required compatibility.
