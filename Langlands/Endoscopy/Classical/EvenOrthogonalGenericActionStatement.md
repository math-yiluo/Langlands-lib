# The generic-action comparison for p-adic quasi-split SO(2m+2)

`Langlands.Endoscopy.EvenOrthogonal.MatrixModel.GenericActionStatement` is the conditional
comparison `Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement` written out for the
quasi-split even special orthogonal group $\mathrm{SO}_{2m+2}(F)$ over a p-adic field $F$. The
general statement and its page describe the mathematics: the tempered Levi identity on a proper
Levi subgroup, the Whittaker normalization of the paired operators $A_a$, and the conclusion
that the self-map built from $A_a$ and a normalized intertwining operator $R_a$ acts by one on
the generic constituent. This is the assumption on the generic constituent in Theorem D.2.1 of
AGIKMS (see the source below). By Remark D.2.2 the orthogonal group $\mathrm{O}_{2n}$ is
treated through its identity component $\mathrm{SO}_{2n}$, which is the group here.

## The specialization

Let $F$ be `Fp : PadicField p`, let $m$ be `rank` and let $d$ be `disc : Fp.Carrierˣ`. The
ambient group $G$ is `EvenOrthogonal.MatrixModel.points rank disc`, the quasi-split
$\mathrm{SO}_{2m+2}(F)$ of discriminant $d$ in the matrix model of
`Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`, with the topology, measurable
structure and nonarchimedean group structure given by the scoped instances of
`EvenOrthogonal.MatrixModel.PadicPoints`. Both the split case ($d$ a square) and the nonsplit
quasi-split case are included. In the general statement one takes

- the induced model $P$ to be `standardParabolic Fp flag` for a standard flag
  `flag : EvenOrthogonal.StandardFlag rank disc`;
- the unipotent subgroup $U$ to be `unipotent rank disc`, the upper unipotent elements of the
  matrix model, which form the unipotent radical of the Borel subgroup stabilizing the
  isotropic flag spanned by the first coordinate vectors;
- the generic character $\chi$ of $U$ to be `whittaker rank disc ψW.complex`, attached to a
  unitary additive character `ψW : UnitaryAdditiveCharacter Fp.Carrier`;
- the Jacquet cell $C$ to be `jacquetCell Fp flag`.

All other data of the general statement are kept as they are: the lift
`w : Lift P P`, the Levi structure (local compactness, total disconnectedness, a Borel
measurable structure and a Haar measure `ν`), the product coordinates `α` with the factor
automorphisms `θ`, the residual slot and the $\mathrm{GL}$ cycles, the fixed inducing classes
`π a` with the paired maps `A a`, the Levi Whittaker datum `U₀`, `χ₀`, `N`, `ψ`, `axis`, the
weights `c` with the transfer relation `Match` and the sum identity on the Levi.

The general statement assumes, for the parabolic and the Jacquet cell to which its last
conclusion is applied, that $P$ and the integration domain of $C$ are closed in $G$, that the
open-cell map $(q,u)\mapsto q\,w_C^{-1}u$ on $P\times\operatorname{dom}C$ is an open
embedding, and that $\chi$ restricted to the integration domain has open kernel. For every
induction with a nonzero Whittaker functional it also assumes that the inflation to $P$ of the
translated representation `w.act (π a)` is smooth. This statement omits these hypotheses;
everything else, including multiplicity one of the Whittaker functionals on the two
inductions, the nonzero Levi functional $\omega$, the Jacquet values $\Omega,\Omega_w$ of
$\omega$ along $C$ and the Whittaker equation $\Omega_w\circ R_a=\Omega$ of Theorem 1.8.1(1),
remains a hypothesis.

The conclusion is the conclusion of the general statement for these data: the comparison of
degrees, the factorization of $A_a$ through factor extensions fixing the Whittaker functionals,
the uniqueness of the paired maps for lifts that differ by a central element of the Levi, the
identity $\omega\circ A_a=\omega$ for every Levi Whittaker functional, and the predicate
`FixesGeneric` for the self-maps `w.selfMap (π a) (R a) (A a)` with respect to $U$ and $\chi$.

## Relation to the general statement

The omitted hypotheses hold for these data, so the general statement implies this one; the
implication is `EvenOrthogonal.MatrixModel.GenericActionReductionStatement` in
`Langlands.Endoscopy.Classical.EvenOrthogonalGenericActionReductionStatement`.
`EvenOrthogonal.MatrixModel.OpenCellHypothesesStatement` (in
`Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellStatement`) contains the closedness,
open-cell and kernel facts and the continuity of the Levi projection $P\to M$. Smoothness of
the inflated translated representation follows from admissibility of `π a`, continuity of the
inverse Levi conjugation `w.levi.symm` and continuity of the projection. This module states the
specialization and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3: Theorem D.2.1 and the discussion preceding
it (pp. 181–182), Remark D.2.2 (the orthogonal group through $G^\circ=\mathrm{SO}_{2n}$) and
Theorem 1.8.1(1) (p. 27). The choice of the standard parabolic subgroups, Jacquet cells and
Whittaker character of the Library's matrix model as the instances of the general statement is
internal to the Library.
