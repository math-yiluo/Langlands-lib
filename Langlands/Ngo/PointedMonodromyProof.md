# Galois translation on the regular geometric fibre

`Langlands.Ngo.pointedMonodromy` proves [the pointed monodromy statement](PointedMonodromy.md).
Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
§1.3.6, pp. 11–12, describes the lift of outer monodromy to a semidirect
product using a pointed Weyl torsor. Here the base point is defined over
$F$ and the group acting is $\operatorname{Aut}_F(\Omega)$ for a separably
closed extension $\Omega/F$. The conclusion concerns abstract group
homomorphisms and makes no continuity assertion.

Let $p$ be the projection from $T=\operatorname{Spec}\Omega$ to
$\operatorname{Spec} F$. The inverse image of the regular open under the
pulled back parameter $c\circ p$ is all of $T$, since this holds for $c$.
For each automorphism $\sigma$, `geometricGalois_projection` shows that
precomposition by $\operatorname{Spec}\sigma$ fixes $p$. Thus the given
lift $x$ and its conjugate $\sigma x$ lie over the same regular parameter.
In the given frame $s$, simple transitivity from
[`pointedOrbit`](PointedOrbitProof.md) gives a unique Weyl label taking
$x$ to $\sigma x$.

Put $t=(s,x)$. Since $T$ has one point, the locally constant label taking
$s$ to $\sigma s$ is determined by a unique $d_\sigma\in D$. The lemma
[`existsUnique_translate`](PointedTranslation.md) combines this element
with the inverse of the Weyl label to give the unique $q_\sigma=(w_\sigma,d_\sigma)$
with
$$
 \sigma t=t\cdot q_\sigma
   = \bigl(s d_\sigma, (w_\sigma^{-1})_s\cdot x\bigr).
$$

By `geometricGalois_mul`, restriction for $\sigma\tau$ applies $\tau$
first and then $\sigma$. Restriction commutes with right translation
by `restrict_translate`, so `translate_mul` gives
$$
 (\sigma\tau)t=\sigma(t\cdot q_\tau)
 = (t\cdot q_\sigma)\cdot q_\tau
 = t\cdot(q_\sigma q_\tau).
$$
The product here uses the change of frame by $d_\sigma$ on the second
Weyl label. Uniqueness forces $q_{\sigma\tau}=q_\sigma q_\tau$.
`MonoidHom.mk'` packages this multiplicative map as a homomorphism,
using cancellation in the target group for the identity law.
Finally `isPointedMonodromy_iff` identifies the translation equation
with the two required formulas. Any other homomorphism satisfying them
has the same value at each $\sigma$ by the same uniqueness argument.
