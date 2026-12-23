# Restricting root bases and their integral lattices

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.10, pp. 297–299, compare bases on $\mathcal A_R^L$ and
$\mathcal A_M^G$ under condition (1) on p. 297. `LeviRootRestriction` gives
the split-coordinate hypotheses for this comparison. The transpose action
$r$ of the matrix `M` restricts characters from $A_R$ to $A_M$. The lower
roots `S` are nonzero and their nonzero restrictions belong to the upper
root set `T`. `f` realizes the real character space in the Euclidean ambient
space. Each lower root is realized by a positive multiple of its normalized
coroot `b`. The kernel of real restriction projects to zero on
$\mathcal A_M^G$. For scaled roots the integral coordinates are numerators
with the same denominator on both sides.

`levis` takes the intersections of lower root kernels in $\mathcal A_R$
whose Euclidean coefficient $d_R^G(M,L)$ is nonzero. `lower L` consists of
the roots vanishing on $\mathcal A_L$. The common rank `n` is the dimension
of $\mathcal A_M^G$. `LeviRootRestrictionStatement` states that restriction
embeds these lower roots into `T` and takes the lower lattice classes into
the upper classes with at most one preimage per Levi. Each lower basis at
this rank recovers its Levi by its joint kernel and maps to an upper basis.

For a lattice $J$, assume the nonvanishing condition on all lifts of bases
in $J$ as in `LiftWeightStatement`. The second conclusion gives the
regrouping on p. 299 for any additive summand $w(B)$,

$$
 \sum_{A\in J}\sum_{B\text{ lifting }A} w(B)
 =\sum_L\sum_{J'\mapsto J}\sum_{B\in J'\text{ for }L} w(B).
$$

Here membership in a lattice class in the sums requires the whole basis
to generate that lattice over the integers. The notation $J'\mapsto J$
uses the image of the entire submodule under $r$. This explains the
identification of the classes on the right with a subset of the upper
classes in the source. The statement is about the indexing of the sums and
does not assert that arbitrary germs modulo null sets restrict to a subtorus.
