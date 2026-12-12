# Closed embeddings of affine similitude schemes

Let \(f \colon A \to B\) be an equivariant homomorphism of finite free algebras with anti-involution over a commutative ring \(R\). If \(f\) has an \(R\)-linear retraction \(r\), `Langlands.Shimura.AlgebraInvolution.SchemeModel.isClosedSubgroup_mapHom` shows that the induced morphism of similitude group schemes is a closed immersion.

The map `coordinateRestriction` evaluates the ambient coordinates on the image of the universal \(A\)-valued similitude under \(1\otimes f\). Applying \(1\otimes r\) recovers the matrix coordinate and its inverse from their images. Each of their basis coefficients therefore comes from a linear combination of the corresponding universal \(B\)-coefficients. The multiplier and its inverse pull back to the respective multiplier generators. These four kinds of elements generate the coordinate algebra, so the coordinate ring map is surjective and its spectrum map is a closed immersion.
