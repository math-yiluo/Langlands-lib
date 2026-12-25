# Preserving the scalar during projection

`Langlands.Endoscopy.Tempered.projectedRemoval` proves
[`ProjectedRemovalStatement`](ProjectedRemovalStatement.md) at all
thirty-one universe levels. The statement keeps both scalar comparisons with
their normalizations: one is the proportionality on projected tests with scalar
\(z=u_0\bigl(\varepsilon(d^{-1}n_1)\bigr)\), where \(d\) is the source index
`TablePlace.sourceIndex` and \(n_1\) the copy number. The other is the comparison
on supported packet tests with scalar \(\varepsilon\). The proof first turns the
regular test for the original matching relation into one for the projected
matching relation `TablePlace.projectedMatch`. It then applies
[`classicalRemoval`](ClassicalRemovalProof.md) to that test, and finally
solves for \(\varepsilon\).

## The projected regular test

Write \(A\) and \(B\) for the source and target expansions of the given
regular test, \(c\) for the source involution `Prow.c`, and
\(c_1=(V_1.c,\mathrm{id})\), \(c_2=(\mathrm{id},V_2.c)\) for the actions
(`productAut`) on the two factors of \(X_1.G\times X_2.G\). The hypotheses
give `OuterCompatible` for \((A,c,t_1)\), \((B,c_1,t_2)\) and \((B,c_2,t_3)\).

* The first part of
  [`outerExpansion`](../Generic/OuterExpansionProof.md) applied to
  \((A,c,t_1)\) shows that \(A'=\) `averagedExpansion A c t₁` is an
  expansion of the source family.
* Applied to \((B,c_1,t_2)\) it shows the same for
  \(B_1=\) `averagedExpansion B c₁ t₂`.
* The private lemma `secondCompatibility` shows that \((B_1,c_2,t_3)\) is
  still `OuterCompatible`. Averaging keeps the Fourier transform and the
  regular orbital distributions, so the second and third parts of
  compatibility are those for \((B,c_2,t_3)\). For the chart condition, take
  \(n\) in the eventual set where \(B_n(t_3x)=B_n(x)\circ c_2^{-1}\). Then the
  averaged chart at \(t_3x\) is the \(c_1\)-average of \(B_n(x)\circ c_2^{-1}\).
  Since \(c_1\) and \(c_2\) act on different factors, the two pullbacks commute
  pointwise, and this equals the \(c_1\)-average of \(B_n(x)\) pulled back along
  \(c_2^{-1}\). After evaluation at a point \((y,z)\) the equality holds by
  definition.
* A second application of `outerExpansion`, to \((B_1,c_2,t_3)\), shows that
  \(B_0=\) `averagedExpansion B₁ c₂ t₃` is an expansion of the target family.

`Transfers A' B₀ M'` holds for the same Lie algebra matching relation, the same
Fourier factor `fourierTransferFactor ψ β β'` and the same transfer factors
\(\Delta\), where \(M'\) is `Prow.projectedMatch V₁.c V₂.c matchTest`. The
first, third and fourth conditions of `Transfers` involve only the Lie algebra
matching, the Fourier transforms and the regular orbital distributions. Since
averaging changes none of these, they are the conditions for \((A,B)\). For
the second condition, let \(x\) and \(y\) be matching Lie algebra tests and
\(n\) large enough that `matchTest` relates \(A_n(x)\) and \(B_n(y)\). The
averaged charts are `outerAverage c (A_n x)` and, by definition of
`projectPair`, `projectPair V₁.c V₂.c (B_n y)`. Hence the pair
\((A_n(x),B_n(y))\) witnesses `projectedMatch`. Replacing in the given
`RegularTest` the expansions, the two expansion proofs and the transfer
condition gives a `RegularTest` for \(M'\). Its Whittaker, linear
independence and normalization fields are unchanged, since averaging keeps
all coefficients and regular distributions.

## Removing the scalar

Apply `classicalRemoval` to the selected connected family, the product
family \(\sigma'\) with weight one, the projected regular test, the given
`SmoothStrong` hypotheses with \(d_r(b,1)=1\), and the assumed
proportionality `Proportional M' op st z`. It gives the first three
conclusions: \(z=1\), \(\mathrm{st}(f')=\mathrm{op}(f)\) for every pair related
by \(M'\), and a nonzero test \(f\) with \(\mathrm{op}(f)=1\).

For the last conclusion assume \(u_0=1\) and \(n_1=d\). The index \(d\) is the
`ECR.Kind.index` of the group kind of the source parameter. A case split on
the kind, followed by `norm_num`, shows that \(d\neq 0\) in \(\mathbb C\).
Unfolding `TablePlace.scale` turns \(z=1\) into
\(1\cdot\bigl(\varepsilon\cdot(d^{-1}d)\bigr)=1\), and cancelling
\(d^{-1}d=1\) gives \(\varepsilon=1\). Finally, the supported comparison
hypothesis states that for every supported packet test \(f\) and matching
endoscopic test \(h\) at \(s_0\), the word component plus the Arthur element,
the endoscopic value is \(\varepsilon\) times `Prow.R.value Prow.p Prow.z f`.
Substituting \(\varepsilon=1\) gives the identity defining
`InducedLabels.Supported Prow.R Prow.p Prow.z`. This comparison concerns the
original supported tests and word, not the projected tests.
