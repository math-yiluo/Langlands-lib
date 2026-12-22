# Projecting the proper auxiliary residuals

Arthur, *A stable trace formula I. General expansions*, §7, pp. 94–95,
(7.3)–(7.4), takes a sum over proper endoscopic representatives and
stable basis indices on their auxiliary extensions. The rearrangement
in §10, p. 139, applies an inductive formula on each of those extensions.
`IdentityAuxiliaries.properSum_eq_project` justifies the intervening step
on one part at the **original** places.

`A.IdentityAuxiliaries p` specifies the smaller coefficient families,
their agreement with the proper inputs as in `A.Uses`, and an identity
part $q_e$ for each proper representative $e$. The hypotheses require
that every stable auxiliary index mapping into $p$ lies in $q_e$ and
that all extended indices in $q_e$ are admissible. These are explicit
compatibilities with the identity part. No assertion about the size of
the original place set is needed.

Write $R_e$ for the ordinary elliptic vector minus the proper sum on
$q_e$. The theorem proves

$$
  P_p=\sum_e \iota(G,e)\,\operatorname{project}_{p,q_e} R_e,
$$

where $P_p$ is the proper sum on $p$. `AuxiliaryTransfer.project` first
takes the stable indices in the extended basis and sends each to its
image on $p$, with zero for irrelevant terms. Thus the identity does
not require prior stability of the auxiliary residuals.

The proof injects the finite support of the lower coefficients into
the disjoint union of the supports of the auxiliary residuals by retaining
the representative and the auxiliary index. The target index can be
recovered from the image, which proves injectivity. The coefficient agrees
by `Uses` and admissibility. A term outside the image has zero projected
vector, since a nonzero image would give a stable index and a preimage in
the proper fibre with nonzero coefficient. Regrouping the finite sum by
representative gives the displayed formula, including multiplicities when
several pairs have the same target index.
