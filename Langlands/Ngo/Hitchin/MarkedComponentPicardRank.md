# Affine rank and conductor on the marked component

`MarkedComponentPicardRankStatement` combines Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§4.8.4 and 4.9.1–4.9.5, in the geometric
form used by §5.6.6. It applies to a smooth proper geometrically connected
curve of relative dimension one, a reduced root datum in `GoodCharacteristic`,
a toral twist split by the specified finite étale torsor, its Weyl action,
and a line bundle \(D\).

## The groups and the point

Let \(r:Z\to U\) be a chart of the regular base of the twisted parameter.
For the pointed anisotropic open the chart map is inclusion, forgetting
the pointing, and projection to the original regular base. The hypothesis
`DeltaExtensionInvariant` ensures that geometric values of `cameralDelta`
compute the levels defined at scheme points. Fix a geometric point \(z\) of
\(Z\) over an algebraically closed field \(\Omega\).

The smooth affine group on the twisted base is `h.commGroup` for the
specified dilation. The application takes the full regular centralizer.
The theorem uses its pullback \(J\) on the geometric curve \(Y\). The map
\(j\) is `A.fixedMap` for the given deck-compatible evaluation, marked
split component \(A\), unit restriction and power coordinates. Its target
\(H\) is fixed by the stabilizer of this same component. In particular
there is no choice of an unrelated map with a prescribed dimension.

## Hypotheses of the comparison

The component projection satisfies `CurveProperties`. The fixed torus is
finite and formally unramified as in Lemma 4.8.4. A neutral norm
presentation is supplied for the induced action. The theorem has no
additional invertibility hypothesis on the order of the stabilizer.
`CameralPicardDiscs` specifies smooth affine groups, the regular-open
isomorphism and the compatible comparison on the bad discs.
`HasPicardDiscProduct` is the geometric product input for the kernel of
extension of torsors with a target trivialization. Both concern \(j\).

Two further premises are explicit. `UnframedPicardPremise` supplies the
smooth model of fppf classes given the indicated bound on sections.
`NeutralNormPropernessPremise` supplies properness of the neutral component
for a model of the normalized group. These general results and the disc
inputs are not conclusions of this statement.

## A single value for the ranks and sums

The dimension \(m\) of the represented stack kernel exists and equals
`cameralDelta` at the geometric parameter. The unframed Picard group of
\(J\) has Chevalley affine rank \(m\), and for every \(n\) membership in
the pulled-back level \(n\) is equivalent to affine rank \(n\). The
normalized group has a smooth model of classes with proper neutral
component. For each unframed source model, the comparison to the kernel
on classes is finite étale surjective. If its unframed ranks are
\((a_0,m)\), every represented rigidification at a regular mark has
ranks \((a_0,n+m)\), where \(n\) is the smooth relative dimension of the
marking group. The theorem includes the forgetful comparison and does
not assert existence of a rigidified model.

Choose section arcs \(\xi_x\) at the geometric points of the curve. The
finite set \(D_0\) of points outside the regular open consists exactly of
those of positive discriminant order \(d_x\) for the root discriminant.
The conductors \(c_x\) satisfy `IsArcConductor` and
\(2\delta_x+c_x=d_x\) with \(\delta_x\) the local Lie defect dimension.
For the same \(m\) as above the formulas are
\[
 m=\sum_{x\in D_0}\delta_x,\qquad
 2m=\sum_{x\in D_0}(d_x-c_x),\qquad
 2m=|I|\deg_X D-\sum_{x\in D_0}c_x .
\]
The local relation makes the natural-number subtractions exact. The last
equality is in the integers and \(I\) indexes all roots.
