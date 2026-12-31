# Forgetting the framing on the fibres of the family

`rigidifiedFamilyRanks` applies `rigidifiedParameterChange` to the given representation at each geometric test. Functoriality of pullback combines the parameter arrows. `associateMark` identifies the two structure maps of the test scheme using the triangle in the slice, then identifies the markings by their underlying maps. This preserves the equality of the presenting group with the geometric fibre.

`framingProjection_of_sections` constructs the comparison with any unframed model using the finite étale bound on sections. Choose such a model from the unframed rank hypothesis. If the projection has relative dimension \(n\), so does its kernel by pullback. The étale map from the marked group to that kernel gives the marked group relative dimension \(n\). Its unit supplies a point, so uniqueness of relative dimension gives \(n=r\).

Transport the smooth affine projection along the equality of presenting
groups. This supplies the missing hypothesis of `picardFamilyRanks` on
the original curve. Write \(d\) for the given relative dimension of the
family and \(m=\Delta(p(z))\) for the unframed affine rank at a geometric
test \(z\) of \(S\). The only pair of Chevalley ranks of the framed fibre
is \((a,r+m)\), with \(a+m+r=d\) and hence \(a+m=d-r\).

The extension invariance of \(\Delta\) lets `picardFamilyRanks` express
the affine dimension at a scheme point \(y\) as \(r\) plus the descended
value at \(p(y)\). For any \(q:T\to S\), the stratum of affine dimension
\(r+n\) of the pulled-back group is the inverse image under \(p\circ q\)
of level \(n\) of this descended function, as a set of points.
