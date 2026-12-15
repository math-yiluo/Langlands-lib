# A tame inducing character with given ambient centre

In positive rank let $F$ be a nonarchimedean local field with the full set of $n$th roots of unity, with $n$ prime to the residue characteristic. Assume the KP diagonal cocycle formula with the Hilbert symbol or its inverse and a normalized integral splitting. Write $S$ for `kpTorusPowerSection` and $\chi$ for the product character of an unramified tuple. Suppose a character $\omega$ of the centre of the whole cover has the prescribed genuine coefficient character, is trivial on the intersection with the lifted integral subgroup and satisfies

$$
\omega(\operatorname{scalarPowerLift}(a))=\chi(a,\ldots,a).
$$

`exists_kpTameTupleCharacter_withCentre` gives a canonical tame inducing datum restricting to $\omega$ on this centre and taking value $\chi(t)$ on $S(t)$.

The construction adapts `KPTameTupleCharacter` and `KPTameCanonicalExtension`. The map `kpCentreToTorus` embeds the ambient centre into the torus centre. The map `kpCentrePowerSection` sends $(z,t)$ to $z S(t)$ there. Every tame inducing element is of this form times the section of an integral diagonal. Indeed the tame coordinate condition splits off a common scalar power with exponent `scalarCenterExponent` and an $n$th power in each coordinate, leaving integral units. Removing the diagonal powers and these units leaves a central element by `cover_mem_center_iff_scalarCenterExponent`.

If $zS(t)$ lies in the lifted integral subgroup, the ratios $t_i/t_j$ are units since their $n$th powers are units. Let $s$ be the constant tuple with entry $t_j$. Then $\chi(t)=\chi(s)$ and $S(t/s)$ belongs to the lifted integral subgroup. Consequently $zS(s)$ belongs both to that subgroup and to the ambient centre. The scalar compatibility gives $\omega(z)\chi(t)=1$. The central extension lemma `exists_unique_extension_of_central_mul` now supplies a character trivial on the integral part. Its kernel is open, giving continuity, and the two restrictions follow by setting either input of the product map to the identity.
