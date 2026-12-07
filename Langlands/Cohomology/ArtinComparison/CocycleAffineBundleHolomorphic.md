# Analyticity of the glued section of a cocycle bundle

Let \(R\) be a complex scheme that is smooth of pure relative dimension
\(n\) over \(\operatorname{Spec}\mathbb C\), with a Zariski cover \(U_a\),
finite coordinate sets \(\kappa_a\) and a regular matrix cocycle \(g\). The
module `CocycleAffineBundle` glues the relative affine spaces
\(\mathbb A^{\kappa_a}_{U_a}\) into the total space of the associated
vector bundle, and `CocycleAffineBundlePoints` builds from holomorphic
coordinate vectors \(v_a\) satisfying the holomorphic cocycle law a section
`pointSection` on complex points. This module shows that this section is
analytic for the manifold structures `smoothSchemePointCharts`. Together
with an algebraicity theorem for analytic sections of proper schemes, this
is the analytic input of Serre's graph argument for sections of algebraic
vector bundles (GAGA §19, Propositions 14–15).

## Affine space over an affine base

- `exists_eval₂_affineSpaceCoord`: over an affine base \(S\), every global
  function on \(\mathbb A^\kappa_S\) is a polynomial in the coordinates
  with coefficients pulled back from \(S\). This is surjectivity of the
  ring map in `AffineSpace.isoOfIsAffine`.
- `regularEvaluation_smoothAffineRationalPointDiffeomorph`: on an affine
  complex scheme smooth of pure relative dimension \(n\), regular
  evaluation at the image of an identity-test point in the affine regular
  atlas is the value of the pulled-back global function.
- `affineSpaceOver κ B` is \(\mathbb A^\kappa_B\) as a complex scheme, with
  projection `affineSpaceOverProj κ B` to \(B\).
- `contMDiff_affineSpaceOver`: let \(B\) be affine and smooth of pure
  relative dimension \(n\), and let \(\mathbb A^\kappa_B\) be smooth of pure
  relative dimension \(d\) over \(\operatorname{Spec}\mathbb C\). A family
  \(f\) of identity-test points of \(\mathbb A^\kappa_B\) on a complex
  charted space is analytic for the point charts if its image in \(B\) is
  analytic and the value of each coordinate along \(f\) is analytic.

The criterion is proved by passing through the diffeomorphism
`smoothAffineRationalPointDiffeomorph` to the affine regular atlas, where
`contMDiff_iff_regularAnalytic` reduces analyticity to analyticity of the
values of all global functions. Writing a global function as a polynomial,
induction on the polynomial reduces to pulled-back functions from \(B\),
which are analytic because the image in \(B\) is, and to the coordinates.

## The glued section

The statements below fix the data above: the cover \(U\), the coordinate
sets \(\kappa\), the cocycle \(g\) and the coordinate vectors \(v\).

- `smoothOfRelativeDimension_totalOver`: if every nonempty \(U_a\) has
  \(r\) coordinates, the total space is smooth of pure relative dimension
  \(r+n\) over \(\operatorname{Spec}\mathbb C\).
- `chartPoint hVa q`: for an open \(V\subseteq U_a\) and a complex point
  \(q\) of \(V\), the point of \(\mathbb A^{\kappa_a}_V\) over \(q\) with
  coordinates \(v_a\) evaluated at \(q\) (`chartPoint_proj`,
  `chartPoint_coord`).
- `chartOver hVa`: the chart \(\mathbb A^{\kappa_a}_V\to\) total space as a
  morphism of complex schemes.
- `pointSection_openOverι`: when the vectors satisfy the holomorphic cocycle
  law, the glued section at the image of \(q\) is `chartPoint hVa q`
  followed by `chartOver hVa`.
- `contMDiff_pointSection`: if every nonempty \(U_a\) has \(r\)
  coordinates and the vectors satisfy the holomorphic cocycle law, then
  `pointSection` is analytic from the \(n\)-dimensional point manifold of
  \(R\) to the \((r+n)\)-dimensional point manifold of the total space.

For the last result, fix a point \(p_0\), an index \(a\) with \(p_0\in
U_a\) and an affine open \(V\) with \(p_0\in V\subseteq U_a\). The
criterion above shows that `chartPoint hVa` is analytic: its image in
\(V\) is the identity, and its coordinates are the holomorphic functions
\(v_{a,k}\), analytic on the points of \(V\) by
`contMDiff_holomorphicSection`. The inclusion of the points of \(V\) is a
local diffeomorphism (`isLocalDiffeomorph_openOverι`), so near \(p_0\) the
section equals `chartPoint hVa` applied to the local inverse and followed
by the chart. Postcomposition with the chart is analytic by
`contMDiff_rationalSchemePointsMap`, which gives analyticity at \(p_0\).
