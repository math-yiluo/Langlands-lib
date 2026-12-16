# Codimension of jet images with affine-plane fibres

`Langlands.AffineJet.jetImageCodimension` proves
`Langlands.AffineJet.JetImageCodimensionStatement` from `JetLoci`. Let $k$ be
algebraically closed, $J$ finite, $F$ the jet morphism at level $N$, and $Z$
an irreducible locally closed subset of the jet space. Suppose the rational
points of each fibre in $Z$ form a finite union of affine $e$-planes, allowing
the empty union. Then $F(Z)$ is constructible and irreducible, and
\[
  \operatorname{codim} F(Z)=\operatorname{codim} Z+e.
\]

## From tuples to closed fibres

For a translate $a+V$ of a subspace of dimension $d$, `plane` chooses a
linear parametrization $L$ of $V$ by $k^d$ and a linear left inverse $G$.
The affine maps $t\mapsto a+Lt$ and $x\mapsto Gx-Ga$ have polynomial
coordinates. Their composite on $k^d$ is the identity. Polynomial
extensionality over the infinite field $k$ gives surjectivity of substitution
along the parametrization. Thus its map on spectra is a closed embedding,
whose image has dimension $d$ by the dimension of a polynomial ring. The
Nullstellensatz identifies the closed points with tuples. Since a closed
embedding reflects closed points, the tuples in this image are exactly
those of $a+V$.

The jet map takes the evaluation ideal of a tuple to that of its evaluated
jet. For a closed point $y$, the locally closed set $Z\cap F^{-1}(y)$
therefore agrees on closed points with a finite union of the closed images
constructed above. In a Jacobson space these two subsets coincide
(`eq_closed_of_agree`). Indeed the closed points determine the closure of
the locally closed set. Any missing part of this closure would be closed
and nonempty, so would contain a closed point. For a nonempty union, one
plane gives the lower dimension bound, and the closure of each point lies
in a plane containing that point, giving the upper bound. This proves the
closed-fibre dimension assertion `jet_fibre` without any disjointness
assumption.

## The dimension calculation

Write $R$ for the polynomial coordinate ring and $p$ for the generic point
of the closure of $Z$. Local closedness gives $p\in Z$. Put $q=F(p)$.
In `quotient_dim`, the quotient maps identify $\operatorname{Spec}(R/p)$
and $\operatorname{Spec}(R/q)$ with the closures of these two points.
The ring endomorphism induces a map $R/q\to R/p$. Restricting its spectrum
to the open corresponding to $Z$ gives a dense morphism $g$ to
$\operatorname{Spec}(R/q)$, since the image contains the generic point.
The commuting square with $F$ identifies the fibres of $g$ with the
corresponding subsets of $Z$ by homeomorphisms (`transfer_dim`). Closed
points of this target remain closed in the ambient space.

By generic flatness, $g$ is flat after restriction over a nonempty open of
its target. Density ensures that its inverse image is nonempty, and this
restriction retains whole fibres (`generic_dim`). In `flat_dim`, choose a
closed source point there. Its image $y$ is closed by the finite type and
Jacobson hypotheses. The fibre has dimension $e$, so
`Langlands.AlgebraicGeometry.Picard.exists_closedPoint_stalk_dim_eq`
gives a closed point in it with local dimension $e$. This point is closed
in the restricted source as well. The flat local dimension formula at this
point adds the local dimension at $y$ to $e$. For an open of the spectrum
of a finite type domain over a field, the local dimension at a closed point
is the dimension of that domain (`closed_stalk`). Applying this on both
sides gives
\[
  \dim(R/p)=\dim(R/q)+e.
\]

Finally the height formula for finite type domains over a field gives
$\operatorname{ht}(r)+\dim(R/r)=\dim R$ for $r=p,q$. Cancelling the finite
dimension of $R/q$ gives $\operatorname{ht}(q)=\operatorname{ht}(p)+e$.
These heights compute the two infima in `schemeCodim` because $p$ and $q$
belong to their respective loci and specialize to every point there.
Continuity gives irreducibility of the image. Chevalley's theorem gives
constructibility since the endomorphism is of finite type and $Z$ is
locally closed in a Noetherian scheme.
