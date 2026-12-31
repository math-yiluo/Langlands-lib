# Stable and rational conjugacy of the quasi-split product at infinity

`Arch.Weil.localDeltaZeroConjugacy` proves
[`DeltaZeroConjugacyStatement`](ArchRelativeStatements.md) for ordinary
local data. At a strongly regular group point the five-term product is
invariant under conjugation by $H(K)$ on the endoscopic side and by
$G(F)$ on the group side. Here $K$ is a separable closure of $F$.
This is the quasi-split comparison of Langlands and Shelstad, *On the
definition of transfer factors* (1987), §1.2(iv)(a), §3.7 and Lemma 4.1.C.

## Rational conjugation

The proof first keeps the torus point and the endoscopic choice fixed.
`change_point` uses [factorization over the separable closure](ArchChoicePoint.md)
to give a new conjugator in the simply connected cover. The centralizer
bound puts the resulting cocycle in the preimage torus $T_{\rm sc}$.
For conjugators with images $y,y'$ in $G(K)$ and a rational conjugator
$g$ taking the first group point to the second, $y'gy^{-1}$ centralizes
the common image. It therefore comes from a point of $T(K)$. In
`mapped_eq` the inverse of that point witnesses cohomology of the two
cocycles after mapping to $T$. This uses rationality of $g$ and requires
no rational lift of $g$ to the cover.

The ordinary local datum makes its central cocycle a coboundary.
`fixed_lift` multiplies $s_T$ by the torus element corresponding to the
inverse central correction. Centrality forces each coroot to evaluate
to one, so the coroot span for the simply connected group gives the
same restriction to the dual of $T_{\rm sc}$. The corrected element is
fixed under the Weil action by the conjugation rule for the datum and
the action on the dual torus. Density and the finite Galois action on
the lattice imply Galois invariance. Naturality and uniqueness of
[sign values](ArchDualityProof.md) now identify the $\Delta_{III_1}$
values via their common image in $H^1(F,T)$. The other four factors
use the unchanged choice.

## Stable conjugation

The proof uses `reembed`, `move_conjugator` and `root_sets` from
[WeilLocalConjugacyProof](WeilLocalConjugacyProof.md). Both choices
supply centralizer bounds. Conjugation descends on the centralizer
tori and gives a new inclusion of the original abstract torus in $H$.
It takes the same point to the conjugate and preserves the roots.
`reindex` transports the endoscopic root data and $\Delta_{III_2}$
across the equality of root sets. The same equality preserves the
root product and discriminant. Finally
[choice independence](ArchIndependenceReduction.md) compares this
transported choice with the specified one at the new pair.
