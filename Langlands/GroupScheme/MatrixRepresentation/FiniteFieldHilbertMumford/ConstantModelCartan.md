# The Cartan decomposition for a group defined over a subfield of the integers

`exists_cartan_baseChange`: let \(L\) be a field, \(G\) a connected reductive
group over \(L\), \(i\colon T\to G\) a maximal torus with \(T\) split, and
\(F\) a nonarchimedean local field whose ring of integers \(\mathcal O_F\) is
an \(L\)-algebra. Write \(G_{\mathcal O}\) and \(T_{\mathcal O}\) for the base
changes along \(\operatorname{Spec}\mathcal O_F\to\operatorname{Spec}L\), and
\(G_F\), \(T_F\) for their further base changes along
\(\operatorname{Spec}F\to\operatorname{Spec}\mathcal O_F\). Every
\(g\in G_F(F)\) can be written
\[
g = y_1\cdot i_F(s)\cdot y_2,\qquad y_1,y_2\in G_{\mathcal O}(\mathcal O_F),\ s\in T_F(F),
\]
where \(y_1,y_2\) are viewed in \(G_F(F)\) through the Library's
`baseChangeSectionHom` (restriction of an integral section to the generic
point) and \(i_F\) is the twice base-changed torus map.

This is the covering part of the Cartan decomposition (Getz–Hahn, *An
Introduction to Automorphic Representations*, Theorem B.5.4) for the
hyperspecial subgroup \(G_{\mathcal O}(\mathcal O_F)\) of the constant model.

## Proof

The proof applies the Library theorem
`Langlands.BruhatTits.Cartan.hyperspecialModelTorusCartan` to:

- the integral model `IntegralModel.ofReductive` of \(G_{\mathcal O}\), whose
  generic identification is the identity. \(G_{\mathcal O}\) is reductive by
  `IsConnectedReductive.isReductive` and `IsReductive.baseChange`, so its
  generic and special fibres are connected reductive by
  `IsReductive.isConnectedReductive_algebraMap`;
- the split torus \(T_{\mathcal O}\) (`IsSplitTorus.baseChange`) with the
  closed embedding \(j=i_{\mathcal O}\) (`IsClosedSubgroup.baseChange`).

The torus \(i\) is maximal on every field-valued fibre
(`IsMaximalTorus.isFibrewiseMaximalTorus` and
`IsFibrewiseMaximalTorus.fieldPoint`). The Library's
`isMaximalTorus_baseChange_comp` moves this from the composite base change to
the two successive base changes, which gives maximality of \(j\) on the
special fibre and on the generic fibre. These maximal tori are split, so they
are maximal split tori by `IsMaximalTorus.isMaximalSplitTorus`. Finally,
`IntegralModel.ofReductive_integralPointMap` identifies the integral points of
the model with the images of `baseChangeSectionHom`.
