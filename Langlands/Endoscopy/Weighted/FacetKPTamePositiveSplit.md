# Positive-depth Lie descent over a tame splitting extension

`Langlands.Endoscopy.Weighted.Facet.KPLieTameDescentPositiveDepthSplitStatement`
restricts `KPLieTameDescentPositiveDepthStatement` to the following situation.
Let `l/F` be a finite Galois extension of nonarchimedean local fields with
compatible valuations. Its ramification index `e` is prime to the residue
characteristic. Let `G` be a connected reductive affine group over `F`.
The additional hypothesis `HasSplitMaximalTorus (baseChanged F l G)` gives
an algebraic torus `T` over `l` and a map `i : T → G_l` such that `T` is
split and `i` exhibits `T` as a maximal torus. This permits an increase
in split rank over `l`.

Use any valid KP building assignment satisfying unramified descent, a Galois
building action on the upper building and a tame descent embedding `emb` for
this action. Assume the apartment axioms over both fields and adjoint
compatibility of both constructed Lie filtrations. For every lower building
point `y`, real `r > 0` and `X : GenericLie 𝒪[F] G`, the assertion is

$$
 X \in \mathfrak g(F)_{y,r}
 \quad\Longleftrightarrow\quad
 X_l \in \mathfrak g(l)_{\mathrm{emb}(y), e r},
$$

where `X_l` is `GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X`. Both lattices
use `kpLieFiltration` on the building. The factor `e` comes from the
normalization of the two orders.

This is an internal restriction of the positive-depth comparison motivated
by Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§12.9.1, Theorem 12.9.2 and Proposition 12.9.4 (pp. 463–465), and the Lie
filtrations in §§13.3.1 and 13.3.3 (pp. 470–471). The splitting hypothesis
allows the centralizer in the upper unramified apartment to be treated by
the split torus calculation. For the issue with general tori see
[the errata note](../../../notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md).
