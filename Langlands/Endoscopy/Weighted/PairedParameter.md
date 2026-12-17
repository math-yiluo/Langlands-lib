# Transport of regular Levi parameters

Let a nonstandard pair with common pinned action $\rho$ and Levi
pair $M$ be given over a local field $F$. Use the same unramified
quotient $\pi$ on both sides. A `RegularParameter` is an ambient
regular Levi Weyl orbit over the separable closure fixed by the
combined absolute Galois and pinned action.

`MapsRegularParameters` specifies the map $j$ on all such orbits.
For every representative $X$ of $b$, the representative obtained
by the dual of the comparison on characters must belong to $j(b)$.
`PairedParameterStatement` asserts existence and uniqueness of this
equivalence with the indices and $2$ invertible.

Fix also a tame grading over residue coordinates $k$, a map $\pi_0$
from the residue Galois group to the common finite group, and the
unit conditions over the tame field and $\bar k$. For the induced
maps $t$ on tame orbits and $f$ on label orbits, both stable predicates
are preserved and reflected. Suppose $e_i$ identify the stable regular
tame parameters with the absolute ones via the field inclusion, as in
`IdentifiesParameters`. Then
$$
  e_2^{-1}(j(b)) = t(e_1^{-1}(b))
$$
on underlying orbits. Integrality of $b$ is equivalent to integrality
of $j(b)$. The first tame orbit has label $z$ exactly when the second
has label $f(z)$. This concerns the entire label relation, including
parameters with singular reduction.

This combines the fixed orbit and graded descriptions of Waldspurger
with the character comparison of Halleck-Dubé. The comparison of the
two descriptions under the nonstandard map is derived here.

## Sources

* J.-L. Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées*, §§6.1–2, pp. 1795–1796 and §7.1, pp. 1809–1811. `waldspurger-2009-changement-integrales-ponderees`, SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
* Halleck-Dubé, Definitions 17.1, 17.3–4 and Proposition 17.5, pp. 172–173. `halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
