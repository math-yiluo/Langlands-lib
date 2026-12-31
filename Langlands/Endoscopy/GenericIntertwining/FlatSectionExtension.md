# Extending intertwining operators from flat sections

The quotient in Arthur, *The Endoscopic Classification of Representations*,
§2.3, (2.3.8), is first defined away from singularities. The internal
criterion here explains how a calculation on flat sections can supply a
holomorphic representative of one entry in `NormalizedEntryGallery`.

## Expansion and extension

For a family of inducing representations `π`, a flat section has constant
restriction to `K`. The proposition `Q.FlatExpansion K π O U f` means that
there are finitely many flat families \(B_i\) and scalar coefficients \(a_i\),
analytic at every point of \(U\), with
\[
 f(s)=\sum_i a_i(s)B_i(s)\quad(s\in O).
\]
The values of \(f\) outside \(O\) are unrestricted. `P.TranslatesExpand`
requires an expansion on \(U\) of each right translate of each flat section
for \(P\), with coefficients analytic throughout \(U\).

Suppose \(G=P K=Q K\), all source sections extend to flat families,
and \(O\subseteq U\subseteq\overline O\) with \(U\) open. Assume the
translate condition for both parabolics. Given a family of intertwining
maps \(A(s)\), suppose that on **the same set** \(O\) the image of each
flat section has a flat expansion with coefficients analytic on \(U\).
The expansion may depend on the section. `LeviParabolic.extend_of_flatExpansion`
produces intertwiners agreeing with \(A\) on \(O\) and satisfying
`HolomorphicEntryAt` at each point of \(U\).

The proof chooses an expansion for each flat input and uses its sum on all
of \(U\). A section at one point determines its flat family by restriction
to \(K\) and Iwasawa decomposition. To check that the resulting maps are
linear, evaluate at a point of \(K\) and apply an arbitrary algebraic
linear functional on the inducing space. The scalar tests are continuous
at each point of \(U\) by analyticity. Additivity and homogeneity hold on
\(O\), hence at the point under consideration by closure. The algebraic
dual separates vectors, and restriction to \(K\) separates sections.

To check equivariance, apply the extended linear map to a translated flat
family and compare with translating the extended image. Both expressions
pass the same scalar tests because applying a linear family to a finite
sum reduces to testing its action on the flat summands. The intertwining
identity on \(O\) therefore persists on \(U\). Outside \(U\) choose the
zero intertwiner. Openness of \(U\) gives the required local expansions.

## Unramified twists

`LeviParabolic.HeightData.translatesExpand` uses the finite-height argument
of `UnramifiedAction` for the entire parameter space \(\iota\to\mathbb C\).
For fixed \(g\), the Iwasawa height of \(kg\) is locally constant in
\(k\in K\) by right \(K\)-invariance and openness. Compactness gives a
finite range. On each level, `Flat.eval_mul_unramified` expresses the
translated section on \(K\) as its value at parameter zero times a single
exponential of a linear form in the parameter.

To recover flat summands, restrict sections at zero to \(K\) and choose a
linear left inverse of this injection. Apply the left inverse to the
individual level functions and extend the resulting sections flatly by
`unramifiedFlat`. The total sum on \(K\) at any parameter is the restriction
of a section at zero, by flat extension back to zero. Thus applying the
left inverse recovers that section, even if an individual level function
does not lie in the image of restriction.

For open \(O\) and \(t\in U\), `SameLeviFamily.hasNormalizedEntryAt_of_flatExpansion`
applies the criterion to \(A(s)=r(s,P,Q)^{-1}J(s,P,Q)\).
`SameLeviFamily.hasNormalizedEntryAt_unramified` supplies flat extensions
and translate expansions from height data. Both results require the
expansions of the quotient on flat inputs as a hypothesis. They leave
the analytic cancellation of poles to the application.
