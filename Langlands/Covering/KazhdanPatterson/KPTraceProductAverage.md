# Central averages for a product decomposition

Suppose $D:L\times A\to G$ is a topological group isomorphism, and $e$ identifies a commutative group $Z$ with the center of $L$. Then `kpTraceProductCenter` identifies $Z\times Z(A)$ with the center of $G$. On elements the map is $(z,b)\mapsto D(e(z),b)$.

For fixed Haar measures on $Z$ and the center of $G$, `kpTrace_product_average` uses `productHaarNormalization` to choose a complementary Haar measure on $Z(A)$ with exactly the required product normalization. The character of the center of $G$ is assumed to restrict to the given character on $Z$. A change of variables, multiplicativity of the character and the product integral formula give a factorization of the central average of a product test. The complementary factor is independent of the test on $L$.

`kpTrace_gl_product_average` takes $L$ to be a general linear group of positive rank over a nonarchimedean local field. The scalar isomorphism identifies the first average with `glCentralAverage`, as used in the local matching relation.
