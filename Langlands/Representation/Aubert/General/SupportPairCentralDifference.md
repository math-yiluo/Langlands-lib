# Central differences across two adjacent support grades

The module `Langlands.Representation.Aubert.General.SupportPairCentralDifference`
works in a locally compact nonarchimedean group \(G\) with semidirect
decompositions \(P=M\ltimes U\), \(Q=L\ltimes V\) and \(Q_1=L_1\ltimes V_1\)
(`IsSemidirectDecomposition`), and a smooth representation \(\tau\) of \(M\).
Write \(W=i_P\tau\) for normalized induction, realized on smooth functions for the
inducing covariance (`parabolicInducingFunctor`), with the right translation
action `Induction.smoothInduced`. For an ordered `(P, Q₁)`-orbit cover `s` of
\(P\backslash G\), the Library's `jacquetSupportFiltration` filters
\(r_{Q_1}i_P\tau\) by the images \(F_k\) of the functions supported in the
initial unions of the first \(k\) orbits.

The main result, `exists_not_mem_step_of_not_relation`, says: let `O` be a
`(P, Q)`-orbit of an ordered cover `t` that lies in the `(j+2)`-nd initial union
of `s` and meets none of the first `j` orbits of `s`. Let \(z\in L\cap P\) and
\(z_1\in L_1\) be the same element of \(G\). If \(z\) does **not** act on the
normalized \(V\)-coinvariants of the orbit piece of `O`
(`Geometric.orbitPiece`, `parabolicCoinvariantsFunctor`) by a scalar modulo the
relations of \(U\cap L\), then for every scalar \(c\) some
\(x\in F_{j+2}\) has \(z_1x-cx\notin F_j\).

## Hypotheses of the main result

- \(G\) is locally compact, nonarchimedean, Hausdorff and \(\sigma\)-compact, and
  \(P\backslash G\) is compact.
- \(P\), \(Q\), \(U\), \(V\) and \(V_1\) are closed, and the Levi projection
  \(P\to M\) of the decomposition of \(P\) is continuous.
- \(U\), as a subgroup of \(P\), is a limit of compact subgroups (`hUc`). Moreover
  \(V_1\le U\le P\), \(P\le Q\) and \(P\le Q_1\).
- `hdecomp`: every \(u\in U\) is \(u=lv\) with \(l\in L\cap U\) and \(v\in V\).
  This is a separate hypothesis. `exists_mul_of_semidirect` proves it from \(U\le Q\)
  and \(V\le U\): take \(l\) the Levi projection of \(u\).
- `hδ`: the inverse half modulus of \(V\) is trivial on \(L\cap U\). This is also a
  separate hypothesis. `parabolicInverseHalfCharacter_eq_one` proves it when \(U\cap L\)
  is a limit of compact subgroups, since a positive character with open kernel is trivial
  there (`positiveCharacter_eq_one_of_isLimitOfCompactSubgroups`).

## Steps of the proof

1. *Unfolding the filtration.* `jacquetSupportFiltration_step_toSubmodule` and
   `jacquetSupportFiltration_obj_apply_mk` identify the steps as images of the
   support submodules `inductionSupport` under the coinvariant map and give the
   normalized action on classes. `exists_sub_mem_relations_of_step` turns
   \((z_1-c)F_{j+2}\subseteq F_j\) into: for every \(f\) supported in the
   `(j+2)`-nd union there is \(g\) supported in the `j`-th union with
   \(a\,zf-cf-g\in R_{V_1}(W)\), where \(a\) is the inverse half modulus of \(V_1\)
   at \(z_1\), a nonzero number.
2. *Restriction.* `sub_mem_support_sup_relations` (from
   `Jacquet.Localization.mem_inf_sup_relations`, applied to the restriction of
   \(W\) to \(P\)) gives, for an open \(P\)-stable \(S\) inside the
   `(j+2)`-nd union with \(S\cap(\text{$j$-th union})\subseteq S'\),
   \(a\,zf-cf\in W_{S'}+R_U(W_S)\) for every \(f\) supported in \(S\).
3. *The orbit pair.* `isOpen_rightInterior` shows that the points whose whole
   right \(Q\)-orbit stays in an open right-\(P\)-stable set form an open set; it
   uses a compact set of representatives for \(Q/P\): every \(q\in Q\) is \(kp\)
   with \(k\) in a compact set and \(p\in P\)
   (`exists_compact_right_representatives_of_compact_quotient`), and the openness
   of two-sided cores (`Support.isOpen_twoSidedCore_of_compact_representatives`).
   `orbitPairOfInterior` intersects this interior with consecutive initial unions
   of `t` to obtain an `OpenOrbitSupportPair` whose difference is `O`.
4. *To the orbit piece.* `compactSupportSection` views a smooth function
   supported in the upper set as a compactly supported section (using the
   compact quotient, `Induction.compactSmoothIso`). `orbitPairCoinvariantMap` is
   restriction to the orbit (`OpenOrbitSupportPair.restriction`) followed by the
   \(V\)-coinvariant class. It is surjective, kills the functions supported in the
   lower set, intertwines \(L\) up to the inverse half modulus
   (`orbitPairCoinvariantMap_apply_levi`), is invariant under \(V\)
   (`orbitPairCoinvariantMap_apply_radical`), and maps \(U\)-relations to
   \((U\cap L)\)-relations (`orbitPairCoinvariantMap_relations`, using
   `hdecomp` and `hδ`).
5. *Conclusion.* `exists_relation_of_vanishing_central_difference` and its
   orbit form `exists_relation_of_vanishing_central_difference_of_orbit` combine
   these steps. For \(a\ne0\), \(z\) acts on the coinvariants of the orbit piece by the
   scalar \(\delta_V(z)\,c/a\) modulo \((U\cap L)\)-relations, where \(\delta_V(z)\) is
   the inverse half modulus of \(V\) at \(z\), which enters through the normalized action
   on the orbit piece. The main result is the contrapositive, with \(a\) the inverse half
   modulus of \(V_1\) at \(z_1\), a unit.

## Provenance

The construction is the support filtration argument of Bernstein and
Zelevinsky (*Induced representations of reductive p-adic groups. I*, §2 and §5)
applied to two parabolics at once. It is derived from the Library's support
filtration (`ParabolicSupportFiltration`), orbit pairs
(`Geometric.OpenSupportOrbitQuotient`) and exactness of coinvariants.
