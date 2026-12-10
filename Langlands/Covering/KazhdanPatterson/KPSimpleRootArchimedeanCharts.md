# Weighted product charts for an adelic simple reflection

Kazhdan–Patterson, *Metaplectic forms*, §II.1, Proposition II.1.2, p. 110,
gives the tensor-product formula for factorizable sections in the second
realization. An adjacent reflection gives rank-one local factors. The pointwise
chart formula here follows from the singleton factorization of the archimedean
argument and the real cotangent and complex polar formulas for arbitrary right
translates.

`exists_kpSimpleRootArchimedeanCharts` concerns two adjacent coordinates in a
restricted-product cover with local homeomorphic projections, open lifted levels
at almost all places and a coefficient group killed by the cover degree. It
uses the representative of the inverse permutation and a unipotent lift family
for the chosen rational splitting. The inducing character on the lifted power
center is continuous, and a monoid homomorphism realizes the lifted power
coroot for the chosen pair. The identity applies to each continuous section
satisfying the Borel inducing law for this character. It holds at every raw
root coordinate and every right translate.

Each factor uses a lifted chart with one nonidentity place in its projection.
Its archimedean projection is smooth in angle coordinates. The chart value at
the transformed root coordinate lies above the standard compact subgroup.
The real chart takes \(x\) to \((\pi/2-\arctan x,0)\). The complex chart takes
\(z\) to \((\arcsin(1/\sqrt{1+\lVert z\rVert^2}),\arg z)\), with the principal
argument. Both charts take values in `ℝ × ℝ`.

The proof applies the local rank-one formula to the leftmost remaining root
argument. The resulting compact factor commutes with the root arguments at the
remaining places because their projected supports are disjoint. Moving that
factor past the remaining arguments allows the same procedure to continue.
This produces the reverse ordered product of compact factors and multiplies
the scalar Mellin weights. The archimedean restriction of the representative
\(b\) and then the right translate \(g\) follow the compact product.
