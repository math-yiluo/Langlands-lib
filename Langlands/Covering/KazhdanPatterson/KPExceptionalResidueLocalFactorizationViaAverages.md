# Local factorization on smooth sections by compact averaging

`KPExceptionalResidueLocalFactorizationViaAverages` is the implication

$$
\texttt{KPExceptionalGlobalKernelKFiniteStatement}
\Longrightarrow
\texttt{KPExceptionalResidueLocalFactorizationStatement}
$$

at a common universe. The theorem `kpExceptionalResidueLocalFactorizationViaAverages`
proves it. The global kernel comparison is a hypothesis on sections finite
under the compact group at infinity. The conclusion concerns **all** smooth
sections of finite level. As in the conclusion's hypotheses, a meromorphic
Eisenstein family on a common regular domain and its normalized residue
$\theta$ on these smooth sections are given.

This is a variant of the local argument of Kazhdan and Patterson,
*Metaplectic forms*, §II.2, Theorem II.2.1, p. 118. It combines the
compact-finite long operator calculation of
`KPExceptionalResidueLocalFactorizationKFiniteReduction` with the averaging
method of `KPResidueAverageIsotypy`. The key is to test vanishing for a fixed
vector of the local principal series while varying the intertwiner.

## Passing vanishing to smooth sections

The lemma [`residue_intertwiner_eq_zero_of_archimedeanFinite`](KPThetaPlaceKernelSectionsOfKFinite.md)
works in positive rank.
Let $j$ map a group into the adelic cover and suppose its image commutes
with the preimage $B$ of the standard compact at infinity. Let $x$ belong
to a complex representation of that group. Assume $\theta(T_0x)=0$ for
every linear intertwiner $T_0$ into the compact-finite sections with the
right action through $j$. For any intertwiner $T$ into the smooth sections
and any finite weight $a$ on $B$, form

$$
  (T_a v)(g)=\int_B a(b)(Tv)(gb)\,dm(b)
$$

with normalized Haar measure $m$. The preimage is compact by properness of
the covering projection. Continuity of the sections gives integrability
and hence linearity in $v$. Commutation with $j$ preserves
the intertwining identity. The average is a section by
`kpExceptionalResidueCompactAverage`. The left translates of the weight
span a finite-dimensional space, so the average is compact-finite by
`InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage`.

The residue averaging theorem also gives continuity of
$b\mapsto\theta(Tx)(gb)$ and identifies its integral against $a$ with
$\theta(T_a x)(g)$, which vanishes by assumption. Thus all its finite-weight
integrals agree with those of zero. `CompactHeightAverage.eq_of_finiteWeights`
gives equality of the continuous functions. Evaluation at the identity
yields $\theta(Tx)(g)=0$ for every $g$.

## Applying the comparison

When $\mathrm{Fin}\,r$ is subsingleton, use the small-rank global kernel
and continuation results and the long-residue factorization in
`kpExceptionalResidueLocalFactorizationProperties_of_inputs`.

In larger rank, restrict the given Eisenstein identities, meromorphy and
residue limits to compact-finite sections. With the covolume-one measure
on the adeles, `kpEisensteinContinuationKFinite` and the assumed global
comparison give a linear long operator on these sections via
`exists_longMap_kFinite`. Its kernel agrees there with the residue kernel.
Its induced transformation law and equivariance give vanishing on $T_0 x$
for every compact-finite intertwiner $T_0$ and every $x$ killed by the
local intertwining integral $I$ (`longMap_eq_zero_kFinite`). Hence
$\theta(T_0 x)=0$.

The embedded finite-place group commutes with $B$ by
`mem_localCommutant_of_eq_ofInfinite`. The preceding averaging argument
therefore gives $\theta(Tx)=0$ for **every** smooth-section intertwiner
$T$ whenever $Ix=0$. Finally `kpEisensteinSections_le_iSup_range` shows
that their ranges span the entire smooth section space.
