# Compact types on infinite slices

`heckeInfiniteTypes` proves `HeckeInfiniteTypesStatement`. Write an
adelic point as \((a,t)\) with infinite component \(a\) and finite
component \(t\). Applying `SeparatedInfinity.twist` with second
argument \(1\) shows that the projection \((a,t)\mapsto(a,1)\)
commutes with the twist. Consequently the twist and its inverse
restrict to inverse continuous maps of the infinite factor. Write
\(\theta_\infty\) for the resulting automorphism and \(\theta_f\)
for the finite component of the twist on the finite factor.

The linear algebra used twice in the proof is that finite row rank
implies finite column rank. If every row of a matrix \(u(x,y)\) lies
in a finite-dimensional space \(E\) of functions of \(y\), its columns
belong to the image of the linear map
\[
 E^*\longrightarrow \mathbb C^X,\qquad
 \ell\longmapsto (x\mapsto\ell(u(x,\cdot))).
\]
Indeed, the column at \(y\) is the image of evaluation at \(y\).

For a slice \(h(a)=f(a,t)\) at a fixed finite point, the two matrices are
\[
 L(a,k)=h(k^{-1}a),\qquad R(a,k)=h(a\theta_\infty(k)),\qquad k\in K.
\]
By `HeckeData.HasBound`, every row belongs to the same finite-dimensional
coefficient space. Thus each translation orbit spans a finite-dimensional
space. The slice is plot-smooth and continuous, and its support lies in
the projection of a compact set since the central subgroup is trivial.
These properties persist under linear combinations. Hence for any
local symmetries the identity on functions embeds the span of the slices
into `smoothCompact`. The theorem `CompactTransfer.finite_test_iff`
gives each image a single finite set of compact types for both actions.

Conversely, for a test \(h\) with such a type bound, apply the same
theorem and transpose argument with the indices interchanged. The
sum of the two resulting row spaces bounds both actions on
\[
 f(a,t)=h(a)\mathbf 1_{K_f}(t).
\]
The open subgroup \(K_f\cap\theta_f^{-1}(K_f)\) preserves the indicator
under left translation and twisted right translation. The indicator
is continuous since \(K_f\) is clopen. Each infinite slice is a scalar
multiple of \(h\), and the support is contained in the compact product
\(\operatorname{tsupp}(h)\times K_f\). Central equivariance is automatic
for the trivial central subgroup. With identity local symmetries the
points compared agree at all places, so the symmetry condition holds.
Finally \(f(a,1)=h(a)\), which proves the range assertion.
