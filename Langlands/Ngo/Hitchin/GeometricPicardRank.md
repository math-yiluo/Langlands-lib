# The affine rank on a chart of the regular base

`GeometricPicardRankStatement` combines the two comparisons in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§4.9.3–4.9.4, in the
form needed for §5.6.6. It concerns geometric points of any scheme
mapping by \(r\) to the regular base of a parameter of the twisted
Chevalley space. For the pointed anisotropic chart, \(r\) is the open
inclusion followed by forgetting the pointing and the map to the
original regular base. The field of the geometric point can be any
algebraically closed field in the indicated universe.

## Data and hypotheses

The base curve is smooth, proper and geometrically connected of relative
dimension one. The reduced root datum, base, `GoodCharacteristic`,
finite étale splitting torsor with its deck sections, dilation and
compatibility of the action in line frames are as in
`CameralPicardDefectStatement`. The function \(\Delta\) is `cameralDelta`
for that very cover and the deck character action. The statement uses
its invariance under extension of algebraically closed fields.

Let \(Y\) be the geometric curve and \(J\) the pullback of the given
smooth affine commutative group \(J_0\) on the twisted base. In the
application \(J_0\) is the full regular centralizer. The hypotheses on
\(j:J\to K\) are `CameralPicardDiscs` and `HasPicardDiscProduct`.
They require the isomorphism over the regular open, identification
on the singular discs with compatible twisted local data, and the
product description for the kernel. These are conditions on the
actual map. The theorem does not construct the normalized model.

The target has finite étale sections, locally constant on tests, and
a smooth unframed Picard model \(Q\) with proper neutral group.
`UnframedPicardPremise` provides ordinary representability for groups
whose sections embed naturally in a finite étale group. No source
Picard model or dimension of the kernel is assumed.

## Conclusions

The global defect, defined by the dimension of a representation of
the **stack kernel** (a torsor together with a trivialization after
extension), exists and equals \(\Delta(zr)\). The **unframed** fppf
classes have a smooth group model. Its neutral Chevalley affine rank is
\(\Delta(zr)\). For every \(d\), the image of the geometric closed point
belongs to the pulled-back level \(d\) exactly when the unframed Picard
group has affine rank \(d\).

For every unframed source model \(L\), forgetting the trivialization
gives a finite étale surjection to the kernel on classes in the sense
of `FiniteEtalePicardReduction`. There is an abelian rank \(a_0\) such
that \(L\) has ranks \((a_0,\Delta(zr))\). For every regular marking and
every representation of the **rigidified** torsors, the framing
projection exists in the sense of `HasFramingProjection`. The marking
group is smooth of some relative dimension \(n\) and the rigidified
model has ranks \((a_0,n+\Delta(zr))\). Existence of a rigidified model
is separate. The result concerns ranks and gives no assertion about
the component group.
