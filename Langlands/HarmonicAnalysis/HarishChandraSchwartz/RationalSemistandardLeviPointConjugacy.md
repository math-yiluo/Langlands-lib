# Conjugacy of semistandard Levis on rational points and on every test scheme

This module proves the converse of
`WavePacketPairing.levisConjugate_of_isRationallyConjugate`: if conjugation by a
rational point `g ∈ G(F)` maps the rational points of the Levi subgroup of a
semistandard index `p` onto those of `q` (`LevisConjugate p q`), then the two
Levi subgroup functors are conjugate on every test scheme
(`p.levi.IsRationallyConjugate q.levi`). Together the two results say that,
for semistandard Levi subgroups over a nonarchimedean local field, conjugacy of
the groups of rational points and conjugacy as subgroup schemes are the same
relation.

The field `F` is a nonarchimedean local field and `G` is a group scheme over
`F`. The proof uses only the parabolic, Levi and radical data carried by the
semistandard index (`isParabolicWithLeviAndRadical`), in particular that the
Levi factor is smooth, affine and connected.

## Mathematical argument

A Levi subgroup `M` of a parabolic subgroup of `G` is a smooth connected
closed subgroup, and `M(F)` is Zariski dense in `M`. If `gM(F)g⁻¹ = M'(F)`, then
`g⁻¹M'g` is a closed subgroup containing the dense set `M(F)`, hence containing
`M`; symmetrically `M` contains `g⁻¹M'g`, so they are equal as subgroup
schemes. This is the standard density argument; compare A. Borel, *Linear
Algebraic Groups*, 2nd ed., GTM 126, Springer (1991), §18, where density of
`G(k)` is proved for connected groups over infinite perfect fields and for
connected reductive groups over any infinite field. The module uses the
Library's density statement `hasDenseRationalPoints_of_localField` for smooth
connected affine group schemes over a nonarchimedean local field.

## Declarations

| Declaration | Statement |
| --- | --- |
| `range_comp_innerIso_hom` | For `f : K ⟶ G` and `g ∈ G(F)`, the range of `f ≫ Int(g)` is the preimage of the range of `f` under `Int(g)⁻¹`, on every test scheme. |
| `isClosedSubgroup_innerIso_hom` | The inner automorphism `Int(g)` of `G` is a closed subgroup embedding (its underlying scheme morphism is an isomorphism, hence a closed immersion). |
| `exists_closed_dense_levi` | The Levi subgroup functor of a semistandard index is the range of a closed subgroup embedding `K ⟶ G` whose source `K` is reduced and has dense rational points. `K` is the Levi factor supplied by `isParabolicWithLeviAndRadical`; it is smooth and connected, so it is reduced (`isReduced_of_smooth_over_field`) and has dense rational points (`hasDenseRationalPoints_of_localField`). |
| `isRationallyConjugate_of_levisConjugate` | `LevisConjugate p q → p.levi.IsRationallyConjugate q.levi`. |

## Proof of `isRationallyConjugate_of_levisConjugate`

Let `g` be the rational point with `g · M_p(F) · g⁻¹ = M_q(F)`, and write
`M_p`, `M_q` as ranges of closed embeddings `l : K ⟶ G`, `l' : K' ⟶ G` with
reduced sources having dense rational points (`exists_closed_dense_levi`). The
witness of `IsRationallyConjugate` is `g` itself, so the claim is
`M_p = M_q.comap Int(g)`.

1. `M_q.comap Int(g)` is the range of `l' ≫ Int(g⁻¹)`
   (`range_comp_innerIso_hom` and `innerIso_inv_hom`), and this composite is a
   closed subgroup embedding (`isClosedSubgroup_innerIso_hom`).
2. On rational points, `(M_q.comap Int(g))(F) = g⁻¹ M_q(F) g = M_p(F)`
   (`SubgroupFunctor.rationalPoints_comap_innerIso_hom_eq_map` and the
   hypothesis).
3. `SubgroupFunctor.range_le_of_dense_rationalPoints` applied to `l` (dense
   rational points of `K`, closed target `l' ≫ Int(g⁻¹)`) gives
   `M_p ≤ M_q.comap Int(g)`, and applied to `l' ≫ Int(g⁻¹)` (dense rational
   points of `K'`, closed target `l`) gives the reverse inclusion.
