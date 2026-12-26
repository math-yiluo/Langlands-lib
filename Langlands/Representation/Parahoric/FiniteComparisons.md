# Comparing finite-dimensional parahoric functors

`Langlands.Parahoric.Pair` specializes the comparisons in `Change` and `Stages`
to the finite-dimensional full subcategories `FD`. The sources for the
comparisons are Crisp–Meir–Onn, arXiv:1607.04486v1, Observation 2.2(2), p. 6,
and Theorem 2.15(4),(7), p. 10, and Dat, arXiv:math/0607405v1, Lemme 2.8,
p. 7. For induction the finite-dimensional versions here concern genuine
products of profinite groups, a special case of the smooth comparisons.

`stages_isProduct` supplies the product hypothesis for the composite from
those of the two stages. Write $H\xrightarrow{\kappa}L\xrightarrow{\iota}G$
for the Levi homomorphisms and $U,V$ and $X,Y$ for the corresponding factors
in $G$ and $L$. The two combined subgroups are closed by compactness of the
original factors and the set factorizations `stages_U` and `stages_V`.
The map
$$
(u,(x,h,y),v)\longmapsto(u\iota(x),h,\iota(y)v)
$$
is surjective onto the new coordinate space by those factorizations.
Following it by the new multiplication map gives the original two bijective
multiplications in succession. Hence the new multiplication is itself bijective.
This argument concerns `IsProduct` and needs no assertion about the choice of
an open normal basis for the composite.

For the four intersection conditions in `Compatible`, `fdChangeRes` and
`fdChangeInd` use the smooth comparisons on each finite-dimensional object.
`fdStagesRes` similarly uses `stagesRes`. In all three cases faithfulness of
the inclusion transfers naturality. Finally `fdStagesInd` identifies iterated
induction with induction for the combined pair by uniqueness of the right
adjoint to restriction on `FD`, using `fdStagesRes` and `fdRightAdj`.
