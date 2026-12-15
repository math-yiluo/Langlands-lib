# Telescoping the rank-one identities

`Langlands.RealReductive.cartanGalleryProduct` proves `CartanGalleryProductStatement` by recursion. At each step read the current root parameter $s_i$ and take the reciprocal branch exactly when $1<|s_i|$. This condition implies that $s_i$ is nonzero. The argument for the multiplier then has modulus at most one on either branch.

Induction using `cartanWallSwitch` proves the bracket and Cartan properties through the last chamber. Reapplying that result at each step supplies the nonvanishing diagonal entries, the variations and the complex minor identities. Taking norms gives

$$Q_{i+1}|z_i|^2=\max(1,|s_i|)^2 Q_i.$$

The proof combines these equations by induction on the number of factors, splitting off the last index of the finite product. It uses no division by an intermediate minor. The empty product gives the initial equality for a gallery of length zero.
