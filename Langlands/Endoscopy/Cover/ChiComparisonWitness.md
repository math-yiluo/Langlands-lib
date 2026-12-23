# Classical χ-data embeddings and the canonical embedding

This module collects the elementary facts about the canonical map of Kaletha,
*On L-embeddings and double covers of tori over local fields*, (4.1.1), and its twists
`IsChiTwist` from `Cover.ChiDataComparison`, together with the consequences of
`ChiComparisonLaw` for the classical L-embeddings of Langlands–Shelstad,
*On the definition of transfer factors*, §2.6, that the transfer factor $\Delta_{III_2}$
of LS §3.5 uses. The consequences take `ChiComparisonLaw` as a hypothesis.

## Elementary facts

- `exists_eq_weilPoint`: every point of the Weil form of an extension is a point
  `weilPoint t q z w`.
- `parameterLift_ext`: two parameter lifts with the same dual components are equal,
  since the Weil components agree by definition.
- `CoverDatum.gaugeChange_self`: the cochain comparing a gauge with itself is trivial.
- `IsChiTwist.apply`: if the canonical map has values
  $f(z,w)=(j(z)\,a(w)s(w),w)$, a twist $\xi$ for χ-data $\chi$ and representatives $A$
  has values $\xi(t,w)=(j(t)\,j(r_p^A(w))\,a(w)s(w),w)$, where
  $r_p^A$ is `WeilChoice.chiParameter`. `IsChiTwist.unique` follows: the twist is determined
  by $\chi$, $\theta$ and $A$.
- `pinnedLift_apply_eq`: under `PinnedProductLaw`, every Galois–Weyl twist representative
  at $w$ is the value $a(w)$ of the pinned lift, by uniqueness of the pinned lift.
- `pinnedLift_conj`: $j({}^{w}\alpha)\,a(w)s(w)=a(w)s(w)\,j(\alpha)$ for the pinned lift.

## Weil matrices

`HasWeilMatrix.apply_one` evaluates at the identity of the dual torus, so
$\xi(1,w)=(c(w),w)$, and `HasWeilMatrix.unique` shows that an embedding has at most one
Weil matrix. With the values of a twist this gives `IsChiTwist.weilMatrix_eq`:

$$
c(w)=j\bigl(r_p^A(w)\bigr)\,a(w)\,s(w).
$$

## Consequences of the comparison law

Fix a canonical map $f$ for a base gauge $p$ satisfying `ChiComparisonLaw`, and continuous
χ-data $\chi$ on the roots. Call a matrix function $c$ classical for $\chi$ if it satisfies
`IsChiEmbedding` for the characters $\chi_\alpha\circ\mathrm{Art}_\alpha$ (`weilChi`).

- `ChiComparisonLaw.classical_eq`: if $f$ is a canonical embedding with pinned lift $a$,
  every classical $c$ for $\chi$ is $c(w)=j(r_p^A(w))\,a(w)\,s(w)$ for some
  representatives $A$; the statement also returns the pinned lift $a$ and the genuine
  character $\theta_\chi$.
- `ChiComparisonLaw.classical_conj`: two classical $c,c'$ for the same $\chi$ satisfy
  $c'(w)=j(g)\,c(w)\,j(g)^{-1}$ for one $g\in\widehat T$ and all $w$. Both are Weil
  matrices of twists, the twists are conjugate by $(j(g),1)$, and evaluation at $(1,w)$
  gives the matrices.
- `ChiComparisonLaw.classical_change` is LS (2.6.3) for classical embeddings. For
  classical $c$ for $\chi$ and further continuous χ-data $\chi'$, the quotient
  $\zeta=\chi'/\chi$ is continuous ζ-data and there are representatives $A$, the genuine
  characters $\theta_\chi,\theta_{\chi'}$, the ordinary character $\delta$ of $\zeta$ and
  the ordinary cocycle $z$ with $z(w)$ the orbit product of $\zeta$ for $A$, such that
  $M(z)=\delta$ for every ordinary torus correspondence $M$ satisfying
  `IsOrdinaryTorusLLC` and `IsInductionCompatible`,
  $\theta_{\chi'}=\theta_\chi\cdot(\delta\circ\pi)$, the function
  $c'(w)=j(z(w))\,c(w)$ is classical for $\chi'$, and every classical function for $\chi'$
  is conjugate to $c'$ under $j(\widehat T)$.
