# Change of order in the Jordan centralizer integral

Write $Z$ for the Jordan centralizer in the determinant-norm-one group, $a(t)$ for the diagonal section of the lower to upper ratio and $dz$ for any left Haar measure on $Z$. With Borel measures and the stated local compactness, separation and countability assumptions, `jordanCentralizer_map_section` gives the equality of measures
$$
(z\mapsto a(t)z)_* dz = |t|\,(z\mapsto za(t))_* dz.
$$
Here $|t|$ is the full idelic absolute value.

The shear and scalar homomorphism `jordanShearScalar` from the additive adèles times the norm-one idèles to $Z$ is continuous and bijective by `jordanNormOne_bijective`. The centralizer is closed, hence locally compact. The open mapping theorem makes this homomorphism a topological isomorphism. By uniqueness of Haar measure, $dz$ is proportional to the pushforward of the product of additive and multiplicative Haar measures.

In these coordinates $a(t)z(tx,u)=z(x,u)a(t)$, by `jordanSection_shear` and centrality of the scalar. The additive Haar character computation `addEquivAddHaarChar_mulLeft_eq_full` gives $|t|\,(x\mapsto tx)_*dx=dx$. Taking the product with Haar measure in $u$, pushing forward and retaining the same proportionality constant on each side gives the formula.
