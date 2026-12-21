# The shifted stable Lie parameter in an unramified diagram

`DiagramUnramifiedParameterStatement` relates the inverse in
Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.3,
p. 151, (1), to the shift in the definition of \(\varphi\) in §5.4,
p. 152. It identifies the geometric orbit in the original Lie algebra
even when its rational locus in the inner form is empty.

## Comparing the two centralizers

Work over a nonarchimedean local field \(F\) of characteristic zero and
put \(K=F^{\mathrm{sep}}\). Fix an unramified diagram, its differential
comparison and [geometric torus charts](DiagramUnramifiedSplitting.md).
Use Lie data `L`, inner data `I` and shift data `S`. The simply
connected barred group at vertex \(b\) is assumed quasi-split.

`DiagramUnramifiedAlignment` identifies the groups at \(m,n\) over
\(F\) with the connected centralizers of \(\epsilon,\eta\), respectively.
It requires agreement of the twist and projection and prescribes the
two torus identifications up to geometric conjugation in the respective
centralizers. On the target side the change of cocharacters is `S.inner`.
The resulting inclusion of \(n\) in the original group is closed with
geometric image \(N\), the neutral twisted centralizer. The target
chart is maximal in that centralizer and gives the indicated torus
transport into the original group.

## Recovering the parameter

For the simply connected and central input coordinates \(x,y\), write
\(t\) for the corresponding Lie vector of the endoscopic torus \(B\).
`Represents` says that \(Y\) goes to the image of \(t\) up to geometric
conjugacy. This is equivalent to membership in the pinned stable toral
class of `L.sourcePoint x y`. In particular the comparison does not
require conjugating \(Y\) into \(B\) over \(F\).

`RegularProduct` uses the character values of two points of \(B(K)\),
the point specified by the diagram and a regular product \(\gamma_B\).
It requires the [centralizer root description and group regularity
test](DiagramAmbientRegular.md), and a scalar function with
\(\exp(0)=1\) satisfying
\[
  \chi(\gamma_B)=\chi(\epsilon)\exp(d\chi(t))
\]
for every character in the chosen coordinates. These are hypotheses
on the product. No analytic property of the scalar function is needed
for the regularity implication.

Under these two conditions the source toral point is regular. There is
a unique [parameter](DiagramLieParameter.md) consisting of the nonempty
barred stable class and the central term \(X_Z^*\). The diagram admits
a splitting and a nonstandard isogeny. Every such choice realizes the
rational decompositions and the transfer from the first simply connected
group to the barred one.

The transported central term \(Z'\) is unique. For each splitting,
`S.shift Z'` bijects the inner rational class locus with the indicated
shifted stable toral class at \(n\). The ambient toral point is regular
and has image \(Z_0\), obtained by applying the inverse differential
to \(t\) and then including the fixed torus. The
[geometric shifted orbit](DiagramShiftStability.md) is exactly
\(N\cdot Z_0\), and every Galois conjugate of \(Z_0\) belongs to this
orbit. Thus the same geometric vector can be used for all splittings.
