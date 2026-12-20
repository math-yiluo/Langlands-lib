# Uniform support of the auxiliary central integral: proof

`Langlands.Endoscopy.Weighted.Unramified.centralSupport` proves
[`CentralSupportStatement`](CentralSupport.md) as the conjunction of
`heightControl`, `uniformCells` and `shiftedCells`. The statement page gives
the conventions and the passages of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.4.2–5, from which the criterion is
derived. The proof uses `Auxiliary.exists_disjointCells_cover` of
[`InducedRegularProof`](InducedRegularProof.md) and
`OrbitalTranslation.onDist_local` of [`ShiftTransport`](ShiftTransport.md).

Fix `D : Auxiliary B`, a class map `q` and `H : AuxiliaryHeight D q`. Write
$\widetilde K$ for the hyperspecial coset `D.ordinary.coset`, the image of
the compact open subgroup $K$ of the ambient group under the chart
$g\mapsto g\delta_0$ at the chosen point $\delta_0$, $\ell_g$ for left translation by $g$ on the twisted space,
$e$ for `H.center`, $K_C$ for the compact open subgroup of $D.C$, and
$z\cdot\tau$ for `D.atCenter z τ`. The unit term is
$r(z\cdot\tau)=J(\mathbf 1_{\widetilde K})(z\cdot\tau)$.

## The hyperspecial coset

* `Ordinary.coset_compact_clopen`: when the twisted space is topological,
  the chart is a homeomorphism (`TwistedSpace.chartHomeomorph`). An open
  subgroup is closed, so $K$ is compact and clopen, and so is its image
  $\widetilde K$.
* `Ordinary.leftHomeomorph` is $\ell_g$ as a homeomorphism, with inverse
  $\ell_{g^{-1}}$. By `Ordinary.left_preimage_compact_clopen`, preimages of
  compact clopen sets under $\ell_g$ are compact and clopen.
* `Ordinary.left_mem_coset_iff`: for $k\in K$, $\ell_k p\in\widetilde K$ if
  and only if $p\in\widetilde K$, since $\ell_k(g\delta_0)=(kg)\delta_0$.

## Height bound and cell constancy

`AuxiliaryHeight.r_atCenter` applies the translation hypothesis of
`AuxiliaryHeight` to the compact clopen set $\widetilde K$:
$$
r(z\cdot\tau)=J\bigl(\mathbf 1_{\ell_{e(z)}^{-1}\widetilde K}\bigr)(\mathrm{lift}\,\tau)
$$
for every $\tau$ in the local dual over a class $c$.

* `AuxiliaryHeight.height_mem`: suppose $v(z)y(c)\notin h(\widetilde K)$.
  For $x\in\ell_{e(z)}^{-1}\widetilde K$, equivariance gives
  $h(\ell_{e(z)}x)=v(z)h(x)\in h(\widetilde K)$, so $h(x)\ne y(c)$. The
  support hypothesis, applied to the compact clopen set
  $\ell_{e(z)}^{-1}\widetilde K$, makes the right side above vanish. Hence
  $r(z\cdot\tau)\ne0$ implies $v(z)y(c)\in h(\widetilde K)$.
* `AuxiliaryHeight.r_atCenter_cell`: let $w\in zK_C$. Then
  $k=e(z^{-1}w)\in K$ by the integrality hypothesis, and since $e(z)$ is
  central, $e(w)=k\,e(z)$. By `Ordinary.left_mem_coset_iff`,
  $\ell_{e(w)}^{-1}\widetilde K=\ell_{e(z)}^{-1}\widetilde K$, so the
  formula above gives $r(w\cdot\tau)=r(z\cdot\tau)$.

`heightControl` is the conjunction of these two results.

## One family of cosets near a compact set

`Auxiliary.resolvesSubmodule P` is the set of distributions resolved by a
fixed finite family $P$. Both clauses of `Auxiliary.Resolves` are linear
equations in $\tau$, so this set is a submodule.

`AuxiliaryHeight.resolves_of_cover` takes a compact set $W$ of classes. The
set
$$
S=v^{-1}\bigl(h(\widetilde K)\,y(W)^{-1}\bigr)\subseteq D.C
$$
is compact: $h(\widetilde K)$ and $y(W)$ are compact as continuous images, a
product of compact sets in a topological group is compact, and $v$ has
compact inverse images of compact sets. `Auxiliary.exists_disjointCells_cover`
gives a finite family $P$ of disjoint cosets covering $S$. For $\tau$ in the
local dual over $c\in W$ the first clause of `Resolves` is
`r_atCenter_cell`. For the second, if $r(z\cdot\tau)\ne0$, then
`height_mem` gives $v(z)=\bigl(v(z)y(c)\bigr)y(c)^{-1}\in
h(\widetilde K)y(W)^{-1}$, so $z\in S$ lies in a coset of $P$.

`uniformCells`: by local compactness of the class space a compact set $E$
of classes lies in the interior $U$ of a compact set $W$
(`exists_compact_superset`).
The family $P$ for $W$ resolves each local dual over $c\in U$, so the
submodule `resolvesSubmodule P` contains their sum.

## Translates of a geometric distribution

In `shiftedCells`, a geometric distribution $\delta$ lies in the sum of the
local duals over a finite set $F$ of classes
(`Submodule.mem_iSup_iff_exists_finset`). `uniformCells`, applied to the
compact set $F$, gives $P$ and an open $U\supseteq F$, and $P$ resolves
$\delta$. For each $c\in F$, $\sigma_a(c)\in U$ eventually along the filter,
since $\sigma_a(c)\to c$ and $U$ is open; as $F$ is finite this holds for all
$c\in F$ at once (`eventually_all_finset`). For such $a$,
`OrbitalTranslation.onDist_local` takes the local dual over $c$ into the
local dual over $\sigma_a(c)$, using the continuity of $\sigma_a$ and the
compatibility of $q$ with the index translation. The translate of $\delta$
therefore lies in the sum of the local duals over $U$ and is resolved by
$P$.
