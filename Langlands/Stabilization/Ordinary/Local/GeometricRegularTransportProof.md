# Transport of the full centralizer

`geometricRegularTransport` proves `GeometricRegularTransportStatement`: for a group morphism $j:M\to G$ of components over a field $K$ of characteristic zero and semisimple $x,y\in M(K)$ that are conjugate over the algebraic closure, $j(x)$ is strongly regular in $G$ if and only if $j(y)$ is.

Write $b$ for extension to the algebraic closure. If $w^{-1}xw=y$ over this field, naturality of extension of sections identifies the two extended images under $j$ up to the inner automorphism given by conjugation with $j_b(w)^{-1}$. The lemma `conjugate_image` constructs that automorphism.

`centralizer_extension` shows that the extension of each full centralizer represents the point centralizer of the extended image. Transport the representing arrow for $j(x)$ by the inner automorphism and apply uniqueness of the representing object for $j(y)$. This gives an isomorphism between the two extended full centralizers. The torus property is preserved by extension and isomorphism and descends to $K$. Apply this argument in both directions.

For semisimplicity, `map_semisimple` restricts each matrix representation of $G$ along $j$. Its matrix at the original point is the matrix of the given representation at the image. This supplies the other condition of strong regularity for each image.
