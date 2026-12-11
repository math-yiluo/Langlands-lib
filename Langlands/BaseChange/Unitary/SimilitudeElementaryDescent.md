# Labesse's descent for elementary parameters of similitude groups

This module proves Lemmas 1 and 2 of Labesse's paper for the elementary
parameters of an unramified similitude datum `D`. Such a parameter `p` provides
a base cocharacter value `t` in the ordinary group, a twisted element `u` in the
upper group whose ordered norm is the base change of `t`, and the standard Levi
subgroups `p.leviF` and `p.leviL` that they determine.

The preliminary lemmas are as follows. In a nonarchimedean local field, the
powers of an element of order one tend to zero (`tendsto_pow_of_ord_eq_one`), and
continuous ring homomorphisms preserve this property (`tendsto_map_pow`).
`mulAut_inv_mem` shows that an automorphism of finite order preserving a subgroup
also preserves it under the inverse. `linearMatrix_eq_scalarDiagonal` recognizes
a diagonal similitude whose diagonal entries are powers of a scalar `π` as the
`uniformizerDiagonal` matrix of `SimilitudeLeviBoundedness`.

The base cocharacter value `t` is the scalar diagonal matrix of the uniformizer
with the weight of the parameter as exponents. Its base change is the scalar
diagonal matrix of the image of the uniformizer, whose exponents are the
`extendedWeight`, the weight read through the base factor under each factor of
the scalar extension (`linearMatrix_baseChange`). The weights separate exactly
the blocks of the standard Levi shapes (`extendedWeight_eq_iff`). Hence `t`
commutes with `p.leviF` and satisfies the boundedness criterion for it. Likewise
the base change of `t` commutes with `p.leviL` and satisfies the boundedness
criterion for it.

`leviDescent_base` is Lemma 1. For every compact open level `K_F` of the ordinary
group, a conjugation between two elements of `(K_F ∩ M_F) t` lies in `M_F`. The
proof applies `leviDescent_id_of_bounded`, using that `K_F ∩ M_F` is compact
because the standard Levi is closed.

`leviDescent_upper` is Lemma 2, for an `ElementaryLeviLevel` `L` attached to
levels `K_F` and `K_L`. A `σ`-twisted conjugation between two elements of
`(K_L ∩ M_L) u` lies in `M_L`, where `σ` is the cyclic generator `D.action`. The
generator preserves `M_L` and `K_L ∩ M_L`, and `u` commutes with every element
of `M_L` (`commute_upper`). By
`leviDescent_of_orderedNorm`, the twisted statement at `u` follows from the
ordinary statement at the norm of `u`. That norm is the base change of `t`, to
which Lemma 1 applies.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed p. 521, Lemmas 1 and 2.
`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
