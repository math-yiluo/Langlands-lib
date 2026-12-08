# The flat constant-term holomorphy at an exceptional point from the normalized intertwining integrals

`KPExceptionalFlatConstantTermHolomorphyStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermReduction`)
asserts that, at an exceptional quasicharacter \(\omega\) of the cover of
\(GL_r(\mathbb A_K)\) of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §II.1, p. 114), every meromorphic continuation \(\psi\) of the
Borel constant term of the Eisenstein series of the flat family through a
section \(f\), multiplied by the normalizing factor
\(C(\nu) = \bigl(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\bigr)^{-1}\), agrees near
\(0\) with a holomorphic function \(H\), on a neighbourhood of \(0\) independent
of the point \(g\).

This module proves that two statements of the Library imply it:

* `KPNormalizedIntertwiningHolomorphyStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement`):
  near every point of the closed positive chamber, every continuation
  \(M(w,\nu)f\) of the intertwining integral of a permutation \(w\) satisfies
  \(\bigl(\prod_{\alpha\in N(w)}\Lambda_\alpha(1+z_\alpha)\bigr)M(w,\nu)f(g)
  = \bigl(\prod_{\alpha\in N(w)}\Lambda_\alpha(z_\alpha)\bigr)h_w(\nu, g)\) with
  \(h_w(\cdot, g)\) holomorphic, on a neighbourhood independent of \(g\); here
  \(N(w)\) is the set of positive roots \(\alpha = (i,j)\), \(i<j\), with
  \(w(j) < w(i)\), and \(z_\alpha = n(\nu_i - \nu_j)\);
* `KPCoverSmoothSectionsStatement` (Bernstein and Lapid, *On the meromorphic
  continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024),
  Theorem 2.3, for the Kazhdan–Patterson cover), of which only the clause
  `KPCoverSmoothIntertwiningMeromorphicContinuation` on the meromorphic
  continuation of the intertwining integrals is used.

The module states the implication as the proposition
`KPExceptionalFlatConstantTermHolomorphyReductionStatement` and proves it. It
does not prove either of the two hypotheses.

[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)

## Statement

```
def KPExceptionalFlatConstantTermHolomorphyReductionStatement : Prop :=
  KPNormalizedIntertwiningHolomorphyStatement.{u} → KPCoverSmoothSectionsStatement.{u} →
    KPExceptionalFlatConstantTermHolomorphyStatement.{u}
```

All three statements are taken at the same universe `u` of the number field
\(K\). The theorem `kpExceptionalFlatConstantTermHolomorphyReduction` proves
this proposition.

## Facts on completed Hecke L-functions

In the namespace `Langlands.Global.HeckeCharacter`, for a Hecke character
\(\chi\) with \(\|\chi\| = \|\cdot\|^k\) on the ideles and a completed L-function
\(\Lambda\) of \(\chi\) (`IsCompletedLFunction`):

* `IsCompletedLFunction.meromorphicOrderAt_ne_top`: \(\Lambda\) has finite
  order at every point. Otherwise, \(\mathbb C\) being connected, \(\Lambda\)
  would vanish on a punctured neighbourhood of \(2-k\); but in the half-plane
  \(1 < k + \operatorname{Re} s\) of absolute convergence,
  `IsCompletedLFunction.exists_mul_mul_eq_one` gives \(D\,\Lambda\,Q = 1\)
  wherever \(\Lambda\) is holomorphic, with \(Q\) the inverse Euler product.
* `IsCompletedLFunction.eventually_ne_zero`: \(\Lambda\) does not vanish on a
  punctured neighbourhood of any point.
* `IsCompletedLFunction.exists_analyticAt_inv_one_add`: for \(k>0\) there is a
  function \(d\) holomorphic at \(0\) such that near \(s=0\), wherever
  \(\Lambda\) is holomorphic at \(1+s\), \(\Lambda(1+s)\neq 0\) and
  \(d(s) = \Lambda(1+s)^{-1}\). The function is \(d(s) = D(1+s)\,Q(1+s)\); the
  point \(1\) lies in the half-plane of absolute convergence because \(k>0\).

## Analysis on \(\mathbb C^r\)

* `isMeromorphicOn_univ_of_differentiable`: an entire scalar function is
  meromorphic (`IsMeromorphicOn`) with domain of holomorphy the whole space.
* `isOpen_setOf_pairwise_ne`, `dense_setOf_pairwise_ne`: the parameters
  \(\nu\in\mathbb C^r\) with pairwise distinct coordinates form an open dense
  set. Density: near any \(x\), the points \(x + z\,(0,1,\dots,r-1)\) have
  pairwise distinct coordinates for all small \(z\neq 0\).
* `inv_prod_mul_eq_of_mul_eq`: the algebra of one normalized Weyl term. For
  finite sets \(\mathrm{Inv}\subseteq\mathrm{Pos}\), nonzero \(a_q\)
  (\(q\in\mathrm{Pos}\)) and \(b_q\) (\(q\in\mathrm{Inv}\)), \(c = a^{-1}\) on
  \(\mathrm{Pos}\) and \(d = b^{-1}\) on \(\mathrm{Inv}\): if
  \((\prod_{\mathrm{Inv}} b)\,G = (\prod_{\mathrm{Inv}} a)\,h\) then
  \((\prod_{\mathrm{Pos}} a)^{-1} G =
  (\prod_{\mathrm{Pos}\setminus\mathrm{Inv}} c)(\prod_{\mathrm{Inv}} d)\,h\).

## The argument for the cover given by `D`

`kpExceptionalFlatConstantTermHolomorphyProperties_of_normalizedIntertwining`
proves `KPExceptionalFlatConstantTermHolomorphyProperties` for the cover given
by `D`, with a finite coefficient group, from a Haar measure \(\mu\) on
\(\mathbb A_K\) of covolume one, from
`KPNormalizedIntertwiningHolomorphyProperties`, and from the hypothesis that
for every quasicharacter \(\omega\) with real exponent \(l\), every permutation
\(w\) and every \(f\in\mathcal F_0(\omega)\) there are a function
\(M(\nu, g)\) and a set \(U\) such that \(\nu\mapsto M(\nu,g)\) is meromorphic
on \(U\) for every \(g\) and \(M\) is a continuation of the intertwining
integral of \(w\) (`IsKPIntertwiningContinuation`). The proof:

1. **Glued continuations.** For each \(w\), `kpChamberGlue` glues the
   normalized intertwining integral `kpNormalizedIntertwining` of the flat
   family \(f_\nu\) on the chamber of convergence with the continuation
   \(M_w\) to a function \(G_w\), meromorphic in \(\nu\) on
   \(U_w\cup\mathcal D\) where \(\mathcal D\) is the convergence set
   (`isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining`). On the dominant
   range, the intertwining integral of every flat family equals
   \(\delta^{w\nu}(t)\,G_w(\nu, g)\) for an Iwasawa diagonal \(t\) of \(g\)
   (`borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining`, written
   `borelHeightCharacter`).
2. **Normalized intertwining integrals near \(0\).** At an exceptional point
   \(n(l_i - l_j) = j - i\) (`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`),
   so \(0\) lies in the closed positive chamber, and the hypothesis
   `KPNormalizedIntertwiningHolomorphyProperties` gives for each \(w\) an open
   neighbourhood \(W_w\) of \(0\) and holomorphic functions \(h_w(\cdot, g)\)
   on \(W_w\) with
   \(\bigl(\prod_{N(w)}\Lambda_\alpha(1+z_\alpha)\bigr)G_w
   = \bigl(\prod_{N(w)}\Lambda_\alpha(z_\alpha)\bigr)h_w\) wherever the factors
   are holomorphic.
3. **Reciprocals of the L-functions.** For each positive root \(\alpha\), the
   root character has absolute value \(\|\cdot\|^{j-i}\)
   (`IsKPAdelicExceptionalCharacter.norm_rootCharacter`), so
   `IsKPAdelicExceptionalCharacter.exists_analyticAt_inv_completedLFunction`
   gives \(c_\alpha\) holomorphic at \(0\) with \(c_\alpha = \Lambda_\alpha^{-1}\)
   near \(0\) wherever \(\Lambda_\alpha\) is holomorphic, and
   `IsCompletedLFunction.exists_analyticAt_inv_one_add` gives \(d_\alpha\) with
   \(d_\alpha(s) = \Lambda_\alpha(1+s)^{-1}\). On a punctured neighbourhood of
   \(0\), \(\Lambda_\alpha\) is holomorphic and nonzero at \(s\) and
   holomorphic at \(1+s\).
4. **One ball.** A ball \(B\) around \(0\) lies in every \(W_w\), carries the
   holomorphy of \(C\) and its product formula, and carries the facts of step 3
   at \(z_\alpha(\nu)\) for every positive root. \(B\) does not depend on \(g\).
5. **The holomorphic function.** For \(g\) with Iwasawa diagonal \(t\),
   \[
   H(\nu) = \sum_w \delta^{w\nu}(t)\Bigl(\prod_{\alpha\notin N(w)} c_\alpha(z_\alpha)\Bigr)
   \Bigl(\prod_{\alpha\in N(w)} d_\alpha(z_\alpha)\Bigr) h_w(\nu, g),
   \]
   which is holomorphic on \(B\).
6. **\(\psi\) is the sum of the Weyl terms.** On the open dense set
   \(U^* = \bigcap_w (U_w\cup\mathcal D)\) the sum
   \(\sum_w \delta^{w\nu}(t)\,G_w(\nu, g)\) is meromorphic
   (`IsMeromorphicOn.sum`). On the convergence set it equals the constant term
   of the Eisenstein series of the flat family
   (`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`), hence agrees
   with \(\psi\) there; `IsMeromorphicOn.eq_of_eqOn_isOpen` gives
   \(\psi = \sum_w \delta^{w\nu}(t)\,G_w\) on the domain \(V\) of \(\psi\)
   intersected with \(U^*\).
7. **Equality at good points.** At points of \(B\cap V\cap U^*\) with pairwise
   distinct coordinates, every \(z_\alpha\) is nonzero, so step 3 applies, and
   `inv_prod_mul_eq_of_mul_eq` turns the relation of step 2 into
   \(C\,G_w = \bigl(\prod_{\alpha\notin N(w)} c_\alpha\bigr)
   \bigl(\prod_{\alpha\in N(w)} d_\alpha\bigr) h_w\); summing over \(w\) gives
   \(C\psi = H\).
8. **Density.** \(C\psi\) and \(H\) are continuous on \(B\cap V\), and the good
   points are dense in it, so \(C\psi = H\) on all of \(B\cap V\).

## The Hilbert-symbol cover

`kpExceptionalFlatConstantTermHolomorphyReduction` chooses the Haar measure
`adeleCovolumeHaar K` of covolume one. For a permutation \(w\), the conjugate
character `kpEisensteinWeylCharacter w ω` is conjugate to \(\omega\) under
\(w\) (`isConjugateCharacter_iff_kpEisensteinWeylCharacter`, with the rational
lift `WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift`), so the
clause `KPCoverSmoothIntertwiningMeromorphicContinuation` of
`KPCoverSmoothSectionsStatement` gives the continuations required by the
argument above, which with `KPNormalizedIntertwiningHolomorphyStatement`
proves `KPExceptionalFlatConstantTermHolomorphyStatement`.
