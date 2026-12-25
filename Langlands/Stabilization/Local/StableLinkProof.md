# Proof of the stable link

`StableSystem.stableLink` proves `StableSystem.StableLinkStatement`. The
argument implements Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.4.1(ii), p. 972. It proves `LinkFormula` at all
ambient groups at once, by well-founded induction on the dimension `S.dim` of
`StableSystem`, and works directly with the subtraction that defines the
stable compact integral `stableIntegral`.

Fix an ambient node `G` and an input `f`, and take the two descriptions of
the principal datum that `LinkData` supplies. For each proper parameter `s`
the child `S.child G s` has smaller dimension (`S.smaller`), so the induction
hypothesis computes the stable compact value of the transfer of `f`, through
its chosen lift. `changeLevis` reindexes this sum by the elliptic projections
via the supplied equivalence. Extending by zero at the other projections
gives exactly the sum of `LinkExpansion.term` for the parameter `some s`.

Apply `LinkExpansion.Principal.link`, with the ordinary link VIII.1.9(3)
assumed by the statement, to the first description of the principal datum.
`principalIntegral_eq` replaces the principal compact integral by the
ordinary one. On the other side, substitute the lower forms of the second
description and apply `LinkExpansion.regroup` backwards. The sum over
parameters splits by `Fintype.sum_option` into the identity term `none`, of
coefficient one by `fullWeight`, and the proper terms just computed.
`subtract_apply` expresses `stableIntegral` as the ordinary value minus the
weighted proper terms. Subtracting them leaves the required sum for the
identity term. This is the argument on p. 972 showing that the discrepancy
$X$ between the two sides vanishes.

Finally, if `θ G l f = 0` for every `l ≠ ⊥`, the corresponding summands of
`LinkFormula` vanish by linearity of `P G l`. Only the bottom term remains,
which gives the reduction to the bottom Levi used in VIII.4.2(1).
