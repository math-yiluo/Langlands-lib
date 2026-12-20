# The generic-action comparison for p-adic Sp and odd SO

`Langlands.Endoscopy.SplitBC.GenericActionStatement` is the conditional comparison
`Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement` written out for the
split groups $\mathrm{Sp}_{2n}(F)$ and $\mathrm{SO}_{2n+1}(F)$ over a p-adic field $F$.
The general statement and its page describe the mathematics: the tempered Levi identity on a
proper Levi subgroup, the Whittaker normalization of the paired operators $A_a$, and the
conclusion that the self-map built from $A_a$ and a normalized intertwining operator $R_a$
acts by one on the generic constituent. This is the assumption on the generic constituent in
Theorem D.2.1 of AGIKMS (see the source below).

## The specialization

Let $F$ be `Fp : PadicField p`, let `fam : Family` choose between $\mathrm{Sp}_{2n}$ and
$\mathrm{SO}_{2n+1}$, and let $n$ be `rank`. The ambient group $G$ is
`SplitBC.points fam rank Fp.Carrier` in the antidiagonal realization of AGIKMS A.3, with the
topology, measurable structure and nonarchimedean group structure given by the scoped instances
of `SplitBC.PadicPoints`. In the general statement one takes

- the induced model $P$ to be `standardParabolic (b := fam) Fp cut` for a set of cuts
  `cut : EvenOrthogonal.Cuts rank`;
- the unipotent subgroup $U$ to be `unipotent fam rank Fp.Carrier`, the unipotent radical of
  the standard Borel subgroup;
- the generic character $\chi$ of $U$ to be `whittaker fam rank ψW.complex`, the pinned
  Whittaker character attached to a unitary additive character
  `ψW : UnitaryAdditiveCharacter Fp.Carrier`;
- the Jacquet cell $C$ to be `jacquetCell (b := fam) Fp cut`.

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
implication is `SplitBC.GenericActionReductionStatement` in
`Langlands.Endoscopy.Classical.SplitBCGenericActionReductionStatement`.
`SplitBC.OpenCellHypothesesStatement` (in
`Langlands.Endoscopy.Classical.SplitBCOpenCellStatement`) contains the closedness, open-cell and
kernel facts and the continuity of the Levi projection $P\to M$. Smoothness of the inflated
translated representation follows from admissibility of `π a`, continuity of the inverse Levi
conjugation `w.levi.symm` and continuity of the projection. This module states the
specialization and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3: Theorem D.2.1 and the discussion preceding
it (pp. 181–182), Theorem 1.8.1(1) (p. 27) and the matrix realization of A.3. The choice of
the standard parabolic subgroups, Jacquet cells and pinned Whittaker character of the Library's
model of these groups as the instances of the general statement is internal to the Library.
