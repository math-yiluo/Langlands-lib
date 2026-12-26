# Partner moves in the second field

Module `Langlands.Endoscopy.Weighted.FacetPairedMove`.

## The statement

`FacetPairedMoveStatement` uses the data of
[`FacetAcrossStatement`](FacetAcross.md). There are two ambient charts `C`
(over `F`) and `E` (over `L`) with the same transport $t$ and common word
normalization, under the Waldspurger prime bound on the character rank. Each
has a restricted chart, `M` and `M'`, for the same root subsystem. The images
of a pair of geometric transporters `g`, `g'` (`Chart.PairedTransporters`) give
the conjugate charts `C.rechart (g ≫ i.hom.hom)` and
`E.rechart (g' ≫ j.hom.hom)` with common transport $s$. Take coordinates
`f`, `b` of `C`, `E` and `f'`, `b'` of the two conjugate charts.

Let $v$ be a position of $t$ and $w$ a position of $s$. Both are tame points
(`TamePoint (ringChar k)`: every coordinate has denominator prime to the
residue characteristic $p$). Suppose some rational element carries $v$ to $w$
in the first field in the sense of `Chart.CarriesTo`. The statement asserts
that there are rational elements $n$ of `C.G` and $n'$ of `E.G`, where $n$ may
differ from the given element, with
`C.CarriesTo (g ≫ i.hom.hom) v w n` and `E.CarriesTo (g' ≫ j.hom.hom) v w n'`
that act on leading terms in the same way. For every depth $d$ whose
denominator is prime to $p$, all $X$ in the lattice of `f'` at $(w,d)$ and all
$Y$ in the lattice of `b'` at $(w,d)$,
$$
  \operatorname{lead}_{f',w,d}(X)=\operatorname{lead}_{b',w,d}(Y)
  \;\Longrightarrow\;
  \operatorname{lead}_{f,v,d}(n^{-1}X)=\operatorname{lead}_{b,v,d}(n'^{-1}Y).
$$
The memberships of $n^{-1}X$ and $n'^{-1}Y$ in the lattices of `f` and `b` at
$(v,d)$ are hypotheses of the implication. They follow from `CarriesTo` by
`Chart.CarriesTo.inv_smul_mem_lattice_iff`. The same pair $(n,n')$ serves
every such depth. No grade isomorphism appears in the statement. Both leading
maps take values in the common residue coordinates `Residues R k`, so the
condition compares the two fields directly.

This file states the proposition and does not prove it.

## From the statement to `FacetAcrossStatement`

`facetAcross_of_pairedMove` proves
`FacetPairedMoveStatement → FacetAcrossStatement` in the universes
`i x y r u u'`. Admissibility of $v$ at $d$ for $t$
(`Transport.Admissible`) gives the position, the tame point and the condition
on the denominator of $d$; the same holds for $w$ and $s$. The statement then
gives $n$ and $n'$.

* `Chart.CarriesTo.exists_gradeEmbedding` ([FacetGradeEquiv](FacetGradeEquiv.md))
  gives, from $n$, additive isomorphisms
  $\tau_d:\texttt{s.grade w d}\simeq\texttt{t.grade v d}$ with
  `GradeEmbedding f f' (𝟙 C.G) n τ_d`.
* For the second field, the lattice condition of `GradeEmbedding b b' (𝟙 E.G) n'`
  is `Chart.CarriesTo.inv_smul_mem_lattice_iff` for $n'$. For the leading
  condition, let $Y$ lie in the lattice of `b'` at $(w,d)$ with leading term
  $a\in\texttt{s.grade w d}$. The leading map of `f'` has range
  `s.grade w d` (`descent`), so $a$ is the leading term of some $Z$ in the
  lattice of `f'`. Then
  $\operatorname{lead}_{b,v,d}(n'^{-1}Y)=\operatorname{lead}_{f,v,d}(n^{-1}Z)=\tau_d(a)$
  by the statement and by the grade embedding of $n$.

The identity group morphisms enter only through
`Lie.targetMapLinear (𝟙 _) _ Y = Y`.

## Origin

The source is Waldspurger, *Endoscopie et changement de caractéristique*
(preprint, `waldspurger-endoscopie-changement-caracteristique-preprint`),
§5.1, PDF pp. 48–49. There $\mathcal M_{d,v}$ is the set of residual data
$\mu=(m,h)$: an element $m$ of the reduced normalizer and an element $h$ of the
residual group, subject to a twisted equation over the residue field. Each
$\mu$ gives a point $\mu(v)$ and isomorphisms $\bar\psi_{\mu,r}$ of the residual
Lie grades over $\mathbb F_q$, for $r\in\mathbb Z_{(p)}$ (5.1 (3)). Lemme 5.1
is stated for points $v,v_1\in V^d_{(p)}$, whose coordinates lie in
$\mathbb Z_{(p)}$. It says that $v\sim v_1$ for the relation defined by
$\mathcal M_{d,v}$ exactly when some rational $g$ carries $v$ to $v_1$. More
precisely, for $\mu\in\mathcal M_{d,v}$ with $v_1=\mu(v)$ there is a rational
$g$ with $g(v)=v_1$ whose adjoint action reduces to $\bar\psi_{\mu,r}$ on every
grade (assertion (iii)).

The residual data involve only the residue field and the common residual
objects, so the same $\mu$ serves both fields. The first half of the proof of
Lemme 5.1 turns $n$ into a residual datum $\mu$. The second half, applied in
the field `L`, gives $n'$ inducing the same $\bar\psi_{\mu,r}$. That second
half lifts $m$ and $h$, then corrects by the cohomological triviality of the
kernel of reduction (as in §1.7 of the same preprint). The statement packages
this comparison for a move into a conjugate chart, uniformly in the depth. The
conjugate chart and the paired transporters account for the geometric
normalizer correction of Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées*
(`waldspurger-2009-changement-integrales-ponderees`), §§6.6–6.8. In the old
coordinates the move is $x=g^{-1}n$, with descent equation
$(g^{-1}\sigma(g))\,\sigma(x)=x$.
