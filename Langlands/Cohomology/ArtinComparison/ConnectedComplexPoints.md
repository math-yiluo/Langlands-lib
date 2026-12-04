# Connectedness of the classical complex point space

Let \(X\) be a complex scheme locally of finite type. Its complex points
`complexPoints X` carry the classical topology of the scheme point
functor, which is the topology used by the classical Artin site
functor.

For affine integral \(X\), the global-section coordinate homeomorphism
identifies the complex points with those of the finitely generated
complex domain \(\Gamma(X)\), which are connected by
`connectedSpace_of_complexDomain`.

`connectedSpace_complexPoints_of_isIntegral` proves connectedness for
integral \(X\). Given two complex points, take affine open
neighborhoods of their underlying scheme points. The two opens meet by
irreducibility. The overlap contains a closed point by the Jacobson
property, and a closed point gives a complex point because \(\mathbf C\)
is algebraically closed. The complex points of each affine open form a
connected subset by the affine case, and the two subsets meet, so
their union is a connected set containing both points.

`connectedSpace_complexPoints_of_smooth` proves connectedness when
\(X\) is smooth over \(\mathbf C\) and connected. The local rings of \(X\) are
domains and \(X\) is locally noetherian, so each point has an
irreducible open neighborhood, and connectedness then gives
irreducibility. Smoothness over the reduced base gives reducedness, so
\(X\) is integral and the previous theorem applies.
