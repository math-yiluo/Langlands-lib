# The orbit on the centralizer for one face: proof

This module proves `InnerOrbitStatement` of
`Langlands.Endoscopy.Weighted.InnerOrbit` as the theorem
`Langlands.Endoscopy.Weighted.Unramified.innerOrbit`, the pair of
`retainedTranslation : RetainedTranslationStatement` and
`innerOrbitPiece : InnerOrbitPieceStatement`. The statement follows the
height separation of Arthur, *The local behaviour of weighted orbital
integrals*, §6, (6.1)–(6.2), applied to the modified weights of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5. The proof below is the one implemented in Lean.

It uses `RootHullStatement` (proved by `rootHull` in
`Langlands.Endoscopy.Weighted.RootWeightProof`), `RayStatement` (proved by
`rayFormula` in `Langlands.Endoscopy.Weighted.ChamberWeightProof`) and
`LeviControlStatement` (proved by `leviControl` in
`Langlands.Endoscopy.Weighted.LeviControlProof`), together with the
Schwartz–Bruhat lemmas on the twisted unit test from
`Langlands.Endoscopy.Weighted.UnitIntegrabilityProof`.

## Translation of the retained weight

`retainedTranslation`. Let $H,H'$ be height systems on the chambers of
$(R,a)$ whose negatives are positive orthogonal, with $H'(P)=H(P)+d$ on
every chamber $P$. The retained weight at the face $V$ is
`twistedWeight` on the Levi roots of $V$ of the height family of the
modified heights $S\mapsto H(V\cup S)$, with modification vectors the
roots $\alpha_i$ for the retained indices $i$ (those whose root lies in
the Levi roots of $V$). By `rootHull` both modified families are
families for the Levi roots of $V$ (the positivity on the face comes
from `isPositiveOrthogonalSet_face`). The translation clause of
`rayFormula` says that `twistedWeight` of such a family does not change
when every chamber value is moved by the same vector. For the family of
$H'$ the vector is $d$: the modification terms are the same for $H$ and
$H'$, so on each chamber $S$ the modified values differ by
$H'(V\cup S)-H(V\cup S)=d$, which `abel` closes after rewriting with the
translation hypothesis. For the family of $H$ the vector is $0$. Both
weights equal the same value of the ray formula, hence each other.

## Height lemmas

For height data $T$ on a chamber $P$:

* `twistedHeight_radical_mul`: $H_P(ux)=H_P(x)$ for $u$ in the radical
  $N_P$. Write $x=nu'k$ by the factorization of $T$; then $ux=n(uu')k$
  with $uu'\in N_P$, and `height_eq` evaluates both sides to the Levi
  height of $n$.
* `twistedHeight_embed_mul`: $H_P(\iota(l)x)=H_M(l)+H_P(x)$ for a Levi
  element $l$, the case $k=1$ of `height_mul`.
* `retainedWeight_congr_face`: the retained weight at $V$ depends only on
  the values of the height system on chambers containing $V$, since only
  the chambers $V\cup S$ enter (`twistedWeight_congr`).

## The inner weight

Write $v(x)=w_V(H_D(x))\,f\big(H^T_Q(j(x)g)-H^T_Q(j(x))\big)$ for
`innerWeight`.

`innerWeight_levi_mul`. Let $r\in M_D(F)$, $k$ in the centralizer level
$K_D$ and $\kappa\in K_G$ with $j(k)g=g\kappa$. Then
$v(\iota_D(r)xk)=v(x)$. For the first factor, the centralizer heights of
$\iota_D(r)xk$ are those of $x$ moved by the Levi height of $r$
(`height_mul`), so `retainedTranslation` applies with $d=H_{M_D}(r)$.
For the second factor, `CoarseIwasawa` gives a Levi element $l$ of $T$
with $j(\iota_D(r))=\iota_T(l)$, so
$j(\iota_D(r)xk)=\iota_T(l)\,j(x)\,j(k)$ and
$j(\iota_D(r)xk)g=\iota_T(l)\,(j(x)g)\,\kappa$. By `height_mul` (with
$j(k)\in K_G$ from the compatibility of levels, and $\kappa\in K_G$) both
coarse heights gain $H_T(l)$, which cancels in the difference.

`innerWeight_factor`. Let $m,n\in D(F)$, $k\in K_D$, with
$j(mn)=u\,\iota_T(l)$ for some $u\in N^T_Q$ and Levi element $l$, and
with $mnm^{-1}$ in the radical of every chamber of the centralizer
containing $V$. Then $v(m(nk))=w_V(H_D(m))\,f(H^T_Q(j(k)g))$. For the
first factor write $m(nk)=(mnm^{-1})(mk)$; on each chamber above $V$ the
radical factor drops out (`twistedHeight_radical_mul`) and the right
factor $k\in K_D$ drops out (`height_right`), so
`retainedWeight_congr_face` reduces to $H_D(m)$. For the second factor,
$j(m(nk))=u\,\iota_T(l)\,j(k)$; the radical $u$ contributes nothing, the
Levi element adds $H_T(l)$ to $H^T_Q(j(k)g)$ (`twistedHeight_embed_mul`),
and `height_eq` gives $H^T_Q(u\,\iota_T(l)\,j(k))=H_T(l)$ because
$j(k)\in K_G$. The difference is $H^T_Q(j(k)g)$.

## The moving orbit

`innerOrbitPiece` builds the moving orbit $W$ on $Y$ with points
$J.P.j\circ W_0.p$, character $\omega=P.\omega\circ j$, test $\phi$,
weight $v$ at the parameters $t(h)$ and scalar $P.\delta$, and checks
the clauses of `IwasawaPiece`.

* The stabilizer $A$ fixes each point $J.P.j(W_0.p(h))$: an element of
  $A$ is $J.P.i$ of an element of the Levi stabilizer, which fixes
  $W_0.p(h)$, and $J.P.i$ intertwines the conjugations (`conj_i`). The
  character is trivial on $A$ because $W_0.\omega$ is the restriction of
  $\omega$ and is trivial on the Levi stabilizer. The weight is left
  invariant under $A\le M_D(F)$ by `innerWeight_levi_mul` with $k=1$,
  $\kappa=1$.
* The test $\phi(y)=U.\mathrm{test}(g^{-1}i(y)g)$ is the composite of the
  twisted unit test with the closed embedding
  $y\mapsto g^{-1}i(y)g$ (`twistedSpace_isClosedEmbedding_conj` composed
  with $i$). It is locally constant by `isLocallyConstant_twistedUnit_test`
  and has compact support because its support lies in the preimage of the
  compact unit coset (`isCompact_twistedUnit_coset`). This gives the
  Schwartz–Bruhat function $\phi'$ supplied to `IwasawaPiece`.
* The character $P.\omega$ is invariant under right multiplication by
  the open subgroup $K_G$, hence continuous
  (`continuous_of_rightInvariant_openSubgroup`), and so is
  $\omega=P.\omega\circ j$.
* Integrability. Let $\kappa(x)=g^{-1}j(x)g$ and
  $K_1=K_D\cap\kappa^{-1}(K_G)$. It is open, as the intersection of $K_D$
  with the preimage of an open subgroup under a continuous homomorphism,
  and compact, as a closed subset of $K_D$. For $k\in K_1$ the character
  is trivial ($j(k)\in K_G$), the test is invariant,
  $\phi(k^{-1}yk)=U.\mathrm{test}(\kappa(k)^{-1}\,g^{-1}i(y)g\,\kappa(k))
  =\phi(y)$ by `twistedUnit_test_conj`, and the weight is right invariant
  by `innerWeight_levi_mul` with $\kappa=\kappa(k)$. The second clause of
  `leviControl` applied to the hypothesis `LeviControl` at
  $J.P.j(W_0.p(h))$ then gives the integrability required by
  `IwasawaPiece`.
* For $x\in D(F)$, the test at the conjugate of $J.P.j(W_0.p(h))$ by $x$
  is $P.f$ at the conjugate by $g$ of $i$ of that point. Since $i$
  intertwines the conjugations, this is the conjugate of
  $i(J.P.j(W_0.p(h)))$ by $j(x)g$. By the hypothesis on the ambient point
  it is the conjugate of $P.p(h)$ by $j(x)g$, as required.
* The product expression: for $x=J.P.i(l)\,n\,k$, `innerWeight_factor`
  with $m=J.P.i(l)$ (its hypotheses are the factorization and radical
  conditions assumed in the statement) gives
  $v(x)=w_V(H_D(J.P.i(l)))\,f(H^T_Q(j(k)g))$, and the hypothesis on the
  Levi weight replaces the first factor by $W_0.v(h)(l)$.

The remaining clauses are hypotheses of the statement passed through
unchanged.
