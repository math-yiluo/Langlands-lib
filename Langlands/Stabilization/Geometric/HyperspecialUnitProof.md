# Adjoint conjugacy of normalized units and their orbital integrals

`Langlands.Stabilization.Geometric.hyperspecialUnit` proves
[`HyperspecialUnitStatement`](HyperspecialUnit.md). Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.1.1, p. 592,
normalize Haar measure to give the hyperspecial subgroup mass one.
Section VI.5.2(1), p. 694, concerns the dependence of a global distribution
on adjoint conjugacy classes of hyperspecial spaces outside a finite set
of places. The theorem here gives the local calculation for the untwisted
unit at one such place.

## Pulling back the unit

Let \(G\) be connected reductive over a nonarchimedean local field \(F\).
Write \(a\) for the automorphism of \(G(F)\) induced by
\(m\in G_{\mathrm{ad}}(F)\). The argument uses the adjoint action itself,
so it requires no lift of \(m\) to \(G(F)\).

In `continuous_act_point`, act on the identity morphism of \(G\) by the
constant morphism \(G\to G_{\mathrm{ad}}\) with value \(m\). This gives
a morphism \(b:G\to G\). Naturality of the action gives \(b\circ x=a(x)\)
for every rational point \(x\). Since \(G\) is affine,
`continuous_rationalPointMap` gives continuity of this postcomposition
map for the rational point topology. Hence \(a\) is Borel measurable.

Let \(K\) be a subgroup of \(G(F)\) with \(K'=a(K)\) open. Injectivity of \(a\) gives \(a^{-1}(K')=K\).
For the fixed Haar measure \(dg\), the premise
`Langlands.HarmonicAnalysis.AdjointInnerHaarStatement` gives \(a_*dg=dg\).
Evaluating on the open set \(K'\) with `Measure.map_apply` gives
\[
 dg(K')=(a_*dg)(K')=dg(a^{-1}(K'))=dg(K).
\]
For \(x\in K\) the two indicators are one and the volume factors agree.
For \(x\notin K\) both indicators vanish. Thus for compact open subgroups
we have
\[
 u_{K'}(a(x))=\frac{1_{K'}(a(x))}{dg(K')}
             =\frac{1_K(x)}{dg(K)}=u_K(x).
\]
The Lean argument uses equality of masses before applying `ENNReal.toReal`
and taking the inverse in \(\mathbb C\). It therefore also proves the
pointwise identity for the formal `normalizedUnit` at infinite mass,
where both functions vanish.

## Changing variables on the quotients

`OrbitalIntegrals.eval_transport` works for any tests \(g,f\) with
\(g\circ a=f\). The hypothesis `R.Transports a` supplies a permutation
\(\sigma\) of the classes preserving the factors \(b_c\). For each \(c\)
it supplies a measurable equivalence \(e_c:Q_c\to Q_{\sigma c}\) with
\((e_c)_*\nu_c=\nu_{\sigma c}\) and \(p_{\sigma c}\circ e_c=a\circ p_c\).

Reindex `R.eval g` by \(\sigma\) using `finsum_comp_equiv`. In its
\(c\)-summand, `MeasurePreserving.integral_comp'` gives the first equality
below, together with preservation of the factor. The orbit map identity
and the pointwise hypothesis give the second.
\[
\begin{aligned}
 b_{\sigma c}\int_{Q_{\sigma c}}g(p_{\sigma c}(q'))\,d\nu_{\sigma c}(q')
 &= b_c\int_{Q_c}g(p_{\sigma c}(e_c(q)))\,d\nu_c(q)\\
 &= b_c\int_{Q_c}f(p_c(q))\,d\nu_c(q).
\end{aligned}
\]
Equality of the summands proves \(R(g)=R(f)\) without exchanging a sum
and an integral. Taking \(g=u_{K'}\) and \(f=u_K\) gives the required
orbital identity for every family with the stated quotient transport.

The source for the normalization and application is
`moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
