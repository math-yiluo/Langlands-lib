# Principal congruence subgroups inside the image of the lifted Iwahori-type subgroup

**The section over the image.** In the setting of the module `LiftedIwahori`, the projection
\(q\) is injective on `liftedIwahori` (`liftedIwahori_projection_injective`, from
`eq_one_of_mem_liftedIwahori`). `liftedIwahoriImage` is the image of `liftedIwahori` in
\(\mathrm{SL}_{r+1}(F)\), and `liftedIwahoriSection` is the inverse of the projection on it, a
homomorphic section (`liftedIwahoriSection_projects`).

**Principal levels.** Now \(F\) carries a valuation (`ValuativeRel`) with valuation ring
\(\mathcal O\) and maximal ideal \(\mathfrak p\). `principalLevelIdeal F a` is \(\mathfrak p^a\)
viewed in \(F\) (`mem_principalLevelIdeal`); it lies in \(\mathcal O\) and is an
\(\mathcal O\)-submodule. For \(a>0\) and \(x\in\mathfrak p^a\), \(1+x\) is a unit of
\(\mathcal O\) (`exists_integralUnit_one_add`). Given \(a>0\) and a subgroup \(V\) of
\(\mathcal O^\times\) containing every unit \(u\) with \(u-1\in\mathfrak p^a\),
`principalIwahoriLevel` is the level data \((\mathcal O,\mathfrak p^a,V)\) of
`IwahoriLevel`.

`mem_liftedIwahoriImage_of_principal`: every \(g\in\mathrm{SL}_{r+1}(F)\) in the principal
congruence subgroup of level \(a\) (Library `Conductor.principalLevelSubgroup`) lies in the
image of the lifted Iwahori-type subgroup for this level data, provided the defect hypotheses
of `LiftedIwahori` hold. The Library's Iwahori factorization of the principal congruence
subgroup (`BlockShape.principalLevelSubgroup_iwahoriProduct_surjective`, for the shape with
blocks of size one) writes \(g=l\,d\,u\) with \(l\) lower unitriangular with entries in
\(\mathfrak p^a\), \(d\) diagonal with entries in \(1+\mathfrak p^a\subseteq V\), and \(u\) upper
unitriangular with integral entries. Comparing determinants gives \(\det d=1\); then \(d\) is the
projection of a lifted torus element with parameters in \(V\) (its simple coroot coordinates are
partial products of its entries), \(l\in L\) and \(u\in U\), so \(g\) is the projection of
\(s^-(l)\,T(\tau)\,s^+(u)\).
