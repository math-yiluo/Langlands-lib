# Partner moves at all positions and depths

Module `Langlands.Endoscopy.Weighted.FacetPairedMoveAll`.

## The statement

`FacetPairedMoveAllStatement` has the data and the conclusion of
[`FacetPairedMoveStatement`](FacetPairedMove.md) without its tameness conditions.
There are two ambient charts `C` (over `F`) and `E` (over `L`) with the same
transport $t$ and common word normalization, under the Waldspurger prime bound on
the character rank. They have restricted charts `M` and `M'` for the same root
subsystem, a pair of geometric transporters `g`, `g'`
(`Chart.PairedTransporters`), and conjugate charts `C.rechart (g ≫ i.hom.hom)` and
`E.rechart (g' ≫ j.hom.hom)` with common transport $s$. Take coordinates `f`, `b`
of `C`, `E` and `f'`, `b'` of the two conjugate charts.

Let $v$ be any position of $t$ and $w$ any position of $s$ (`Transport.Position`).
Their values may have arbitrary rational denominators. Suppose some rational
element carries $v$ to $w$ in the first field in the sense of `Chart.CarriesTo`.
The statement asserts that there are rational elements $n$ of `C.G` and $n'$ of
`E.G`, where $n$ may differ from the given element, with
`C.CarriesTo (g ≫ i.hom.hom) v w n` and
`E.CarriesTo (g' ≫ j.hom.hom) v w n'` such that, for every rational depth $d$, all
$X$ in the lattice of `f'` at $(w,d)$ and all $Y$ in the lattice of `b'` at $(w,d)$,
$$
  \operatorname{lead}_{f',w,d}(X)=\operatorname{lead}_{b',w,d}(Y)
  \;\Longrightarrow\;
  \operatorname{lead}_{f,v,d}(n^{-1}X)=\operatorname{lead}_{b,v,d}(n'^{-1}Y).
$$
As in `FacetPairedMoveStatement`, the memberships of $n^{-1}X$ and $n'^{-1}Y$ in the
lattices of `f` and `b` at $(v,d)$ are hypotheses of the implication, and one pair
$(n,n')$ serves every depth.

This file states the proposition and does not prove it.

## Relation to the tame statement

`pairedMove_of_all` proves
`FacetPairedMoveAllStatement → FacetPairedMoveStatement` in the universes
`i x y r u u'`. The tame statement has the extra hypotheses
`TamePoint (ringChar k) v`, `TamePoint (ringChar k) w` and, in its conclusion,
restricts to depths whose denominator is prime to the residue characteristic. The
proof forgets these hypotheses and applies the statement here.

## Origin

The model is Waldspurger, *Endoscopie et changement de caractéristique* (preprint,
`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`), §5.1,
PDF pp. 48–49, Lemme 5.1, especially (iii). The lemma is stated for points
$v,v_1\in V^d_{(p)}$, whose coordinates lie in $\mathbb Z_{(p)}$, and the diagram
(iii) for depths $r\in\mathbb Z_{(p)}$. Its proof chooses a tame $e$ with
$ev\in X_*$. Over $F_e$ it writes the image of the move as $m_Fh_F$ with
$m_F\in N(F_e)$ and $h_F\in G_v(\mathcal O_e)$, by the definition of the building.
The hypothesis $v\in V^d_{(p)}$ places the twisted Galois expression
$h_F\,d_F(\gamma)\gamma(h_F^{-1})d_F(\gamma)^{-1}$ in $G_v(\mathcal O_e)$, which
then reduces to the residual group. In the converse direction the residual pair is
lifted and corrected by the cohomological triviality of the kernel of the reduction
(§1.7 of the same preprint).

The statement here extends the lemma to all positions and all depths. The source
does not contain this extension. The intended argument is the same, with the
stabilizer of $v$ over $F_e$ and its reduction for the integral root cuts at $v$
taking the place of $G_v(\mathcal O_e)$ and $\bar G$. In splitting coordinates
these cuts depend only on the root datum, the values of $v$ and the tame value
group, so the residual objects are common to both fields. Only coordinates whose
depth cut lies in the tame value group can have a nonzero leading term: this is
built into `Transport.grade`, whose torus part vanishes when the residue
characteristic divides the denominator of $d$ and whose root part at $a$ vanishes
when it divides the denominator of `rootDepth v d a`. The same extension is made in
[`FacetMotionStatement`](FacetMotion.md), which
[FacetMotionPaired](FacetMotionPaired.md) derives from the statement here.
