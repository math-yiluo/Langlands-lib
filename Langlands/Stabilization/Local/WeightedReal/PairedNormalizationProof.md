# Proof of comparison with the ordinary µ normalization

`pairedNormalization` proves `PairedNormalizationStatement` of
`Langlands.Stabilization.Local.WeightedReal.PairedNormalization` (see
[PairedNormalization](PairedNormalization.md)). The proof file imports
only the statement module; besides the definitions available there it
uses lemmas of Mathlib.

## Notation

Fix \(x\in\) `regularAxis a A r s`, a chamber \(S\) and a displacement
\(\Lambda\in a^*\). As in the statement,
\[
 R_S(\Lambda)=\prod_{\alpha\in A\cap S}
 r_\alpha\big(i(x+\Lambda)(\alpha|_a)\big)
\]
is `rootProduct a A r x S Λ`, \(S_S(\Lambda)\) is the same product with
the opposite factors \(s_\alpha\), and \(D_S=R_SS_S\). The forward and
backward operators are
\(J_S(\Lambda)=R_S(\Lambda)N_S(x+\Lambda)\) and
\(J'_S(\Lambda)=S_S(\Lambda)N_S(x+\Lambda)^{-1}\).

Since \(N_S(x+\Lambda)^{-1}N_S(x+\Lambda)=1\), the private lemma
`pair_product` gives
\[
 J'_S(\Lambda)J_S(\Lambda)=D_S(\Lambda)\cdot 1_H ,
\]
the scalar \(D_S(\Lambda)\) embedded in \(\operatorname{End}(H)\) by the
algebra map. All later computations with the composite
`RegularWeight.product` reduce to computations with these scalars.

## Analytic regularity

**Nonvanishing.** `regularAxis` requires
\(r_\alpha(i\,x(\alpha|_a))\neq 0\) and
\(s_\alpha(i\,x(\alpha|_a))\neq 0\) for every \(\alpha\in A\). Each
factor of \(R_S(0)\) is such a value or \(1\), so the private lemma
`root_ne` gives \(R_S(0)\neq 0\), and likewise \(S_S(0)\neq 0\).

**Analyticity of the products.** `regularAxis` also requires that every
\(r_\alpha\) be complex analytic at \(i\,x(\alpha|_a)\). The private lemma
`root_analytic` shows that \(\Lambda\mapsto R_S(\Lambda)\) is real analytic
at \(0\) on \(a^*\). For \(\alpha\in A\cap S\) the factor is
\(r_\alpha\circ g\) with
\(g(\Lambda)=i\,(x(\alpha|_a)+\Lambda(\alpha|_a))\); the map \(g\) is the
complex embedding of an affine function of \(\Lambda\), because evaluation
at \(\alpha|_a\) is a continuous linear functional, hence real analytic,
and \(r_\alpha\) is real analytic at \(g(0)\) by restriction of scalars.
The other factors are the constant \(1\), and a finite product of analytic
functions is analytic (`Finset.analyticAt_prod`). The same applies to
\(S_S\).

**The conditions of `RegularWeight.RegularData`.** The private theorem
`regular_data` verifies the three fields.

* *Base point.* For \(c\neq 0\) and a linear isometric equivalence \(e\),
  the private definition `scaled` makes \(c\,e\) a continuous linear
  equivalence with inverse \(c^{-1}e^{-1}\). Hence
  \(J_S(0)=R_S(0)N_S(x)\) is invertible. The composite
  \(J'_S(0)J_S(0)=D_S(0)\cdot1_H\) is a unit because
  \(D_S(0)=R_S(0)S_S(0)\neq 0\).
* *Smoothness.* By hypothesis \(\Lambda\mapsto N_S(x+\Lambda)\) and
  \(\Lambda\mapsto N_S(x+\Lambda)^{-1}\) are real analytic at \(0\) in
  operator norm, so the products \(J_S=R_S\cdot N_S(x+\cdot)\) and
  \(J'_S=S_S\cdot N_S(x+\cdot)^{-1}\) of a scalar analytic function with an
  operator-valued one are analytic at \(0\). The space \(H\) is finite
  dimensional, and so is every \(K_S\), being linearly isometric to \(H\);
  hence the operator spaces \(H\to K_S\) and \(K_S\to H\) are complete.
  With values in a complete space a function analytic at a point is
  analytic on a neighbourhood of it
  (`AnalyticAt.eventually_analyticAt`), and analytic functions are
  \(C^\infty\). As `parabolics R a` is finite
  (`Filter.eventually_all_finset`), there is a single neighbourhood of
  \(0\) on which every \(J_S\) and \(J'_S\) is \(C^\infty\).
* *Walls.* These are the identities of the next section. They hold for
  every \(\Lambda\) on the wall, so the neighbourhood in this field is
  taken to be the whole space \(a^*\).

## Wall identities

Let \(S,T\in\) `parabolics R a` be adjacent along \(v\)
(`IsAdjacentAlong R a S T v`) and let \(\Lambda(v)=0\).

**Scalar identity.** The private lemma `root_wall` proves, using
\(A\subseteq R\) and \(R_S(0)\neq0\),
\[
 R_T(\Lambda)=\frac{R_T(0)}{R_S(0)}\,R_S(\Lambda).
\]
After clearing the denominator this is
\(R_T(\Lambda)R_S(0)=R_T(0)R_S(\Lambda)\), which is proved factor by factor
over \(\alpha\in A\). If \(\alpha|_a=t\,v\) for some real \(t\), then
\(\Lambda(\alpha|_a)=t\Lambda(v)=0\), so the factor of \(\alpha\) is the
same at \(\Lambda\) and at \(0\), for \(S\) and for \(T\). Otherwise
\(\alpha\in R\) and the third clause of `IsAdjacentAlong` gives
\(\alpha\in S\iff\alpha\in T\), so the factors of \(\alpha\) in the
products for \(S\) and for \(T\) coincide. In both cases the two sides
have the same factor of \(\alpha\). The same lemma applies to \(S_S\),
\(S_T\).

**Unitary identity.** The private lemma `unitary_wall` applies
`RankOneTransitions` to the parameters \(x\) and \(x+\Lambda\), which have
the same value at \(v\). Inverting the resulting equality of transitions
gives
\(N_T(x)N_S(x)^{-1}=N_T(x+\Lambda)N_S(x+\Lambda)^{-1}\), that is,
\[
 N_T(x)N_S(x)^{-1}N_S(x+\Lambda)=N_T(x+\Lambda).
\]

**The fixed factors.** Put \(c_r=R_T(0)/R_S(0)\) and
\(c_s=S_T(0)/S_S(0)\), both nonzero. The left factor is the continuous
linear equivalence
\(\mathcal A=c_r\,N_T(x)N_S(x)^{-1}:K_S\to K_T\) (`scaled`), and the right
factor is the unit \(\mathcal C=c_rc_s\cdot 1_H\). Neither depends on
\(\Lambda\). The two identities above give
\[
 J_T(\Lambda)=R_T(\Lambda)N_T(x+\Lambda)
 =c_rR_S(\Lambda)\,N_T(x)N_S(x)^{-1}N_S(x+\Lambda)
 =\mathcal A\,J_S(\Lambda),
\]
and, with `pair_product` and the scalar identity for \(r\) and for \(s\),
\[
 J'_T(\Lambda)J_T(\Lambda)=D_T(\Lambda)\cdot1_H
 =c_rc_s\,D_S(\Lambda)\cdot1_H
 =J'_S(\Lambda)J_S(\Lambda)\,\mathcal C .
\]
These are the two equalities required in the field `walls`.

## Comparison of the two operator formulas

**Expansion of the µ factor.** With the constant initial family \(1\),
the private lemma `factors` expands
`regularMuFamily a A r s (fun _ _ _ => 1) x S Λ`. By `muNormalize` and
`correct` it is a product over \(\alpha\in A\cap S\) of
`relShift` \(\mu_\alpha\) at \(\Lambda(\alpha|_a)/2\), where
\(\mu_\alpha=(f_\alpha g_\alpha)^{-1}\) for the factors
\(f_\alpha,g_\alpha\) of \(r_\alpha,s_\alpha\) on the root line, times the
product of `relShift` \(f_\alpha\) at \(\Lambda(\alpha|_a)\). Since
`relShift` \(h\,(t)=h(0)^{-1}h(t)\), and since in a field the totalized
inverse is multiplicative and an involution, the products recombine into
\[
 \big(D_S(0)\,D_S(\Lambda/2)^{-1}\big)\,\big(R_S(0)^{-1}R_S(\Lambda)\big),
\]
where \(\Lambda/2\) is \((2)^{-1}\cdot\Lambda\) and
\(\big((2)^{-1}\cdot\Lambda\big)(\alpha|_a)=\Lambda(\alpha|_a)/2\). This
identity holds for every \(\Lambda\), with the convention \(0^{-1}=0\).

**Equality of the chamber families.** The private lemma `chamber_eq`
proves `RegularWeight.chamber a J J' = regularBlock a A r s N x 1 1`. By
definition
\[
 \texttt{chamber}_S(\Lambda)=
 \big(J'_S(0)J_S(0)\big)\,
 \operatorname{Ring.inverse}\big(J'_S(\Lambda/2)J_S(\Lambda/2)\big)\,
 J_S(0)^{-1}J_S(\Lambda).
\]
The inverse of \(J_S(0)=R_S(0)N_S(x)\) is
\(R_S(0)^{-1}N_S(x)^{-1}\), checked as a two-sided inverse
(`ContinuousLinearMap.inverse_eq`). By `pair_product` the first two
factors are \(D_S(0)\cdot 1_H\) and
\(\operatorname{Ring.inverse}(D_S(\Lambda/2)\cdot1_H)\). The algebra map
\(\mathbb C\to\operatorname{End}(H)\) carries the totalized inverse of
\(\mathbb C\) to `Ring.inverse` (`map_inv_eq_ringInverse_map`), also when
\(D_S(\Lambda/2)=0\), where both sides vanish. So the chamber operator is
\[
 D_S(0)\,D_S(\Lambda/2)^{-1}\,R_S(0)^{-1}R_S(\Lambda)\;
 N_S(x)^{-1}N_S(x+\Lambda),
\]
a scalar times the shift `TraceChambers.shift a N x S Λ`. With both outer
test operators equal to the identity, `OperatorNormalization.block`
is this shift, and `regularBlock` multiplies it by the scalar of
`factors`. The two families of operators therefore coincide for every
chamber and every displacement, not only near \(0\) or off the
singular hyperplanes.

## The two limits

`RegularWeight.weight R a J J'` is by definition the `limUnder`, along
\(0\) within `BanachWeight.regular R a`, of
`BanachWeight.weightedSum R a (RegularWeight.chamber a J J')`, and
`OperatorNormalization.limitOp R a D` is the `limUnder` of
`weightedSum R a D` along the same filter. After rewriting the chamber
family by `chamber_eq`, the two sides are the same term and agree by
definition. This is an equality of the values chosen by `limUnder`; the
proof does not show that either limit exists. Under the additional
hypotheses `IsRootSet R` and `IsLeviSpace R a`, convergence is the
content of `RegularWeightStatement`, whose hypothesis
`RegularData R a J J'` is the first conclusion proved here.
