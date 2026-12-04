# Extension-field values of points of a scheme analytification

Let \(K\) be a complete nontrivially normed nonarchimedean field and \(X\) a
scheme locally of finite type over \(K\). The field, scheme and coordinate rings
have carriers in the same universe. On an affine open \(U\), an algebra map
\(\varphi \colon \Gamma(U,\mathcal O_X)\to L\) to a normed extension field
defines the multiplicative seminorm \(a\mapsto \lVert\varphi(a)\rVert\).
The scalar map of the normed algebra is isometric, so this seminorm extends
the norm of \(K\). `chartExtensionPoint` realizes it in the chosen affine
analytification by the range theorem for coordinate seminorms.

Precomposition of the algebra map with restriction from a larger affine open
agrees with analytification of the inclusion. When two affine chart
presentations give the same morphism \(\operatorname{Spec}L\to X\), its single
scheme point lies in an affine open contained in both charts. The unique
coordinate maps for this smaller open restrict to the given ones. The gluing
relations therefore identify the two analytic points.

`exists_chartExtensionPoint` realizes each point of an affine chart over a
normed extension field in the same universe as \(K\). Choose a bounded
affinoid chart containing the point and take the normed fraction field of the
quotient by its spectrum point's kernel. Evaluation in that field reproduces
the coordinate seminorm, which determines the analytic point. The construction
uses the residue fraction field before completion.

The coordinate seminorm description and the realization by field-valued
points follow Berkovich, *Spectral Theory and Analytic Geometry over
Non-Archimedean Fields* (1990), Theorem 3.4.1(i) and its proof, pp. 63–64, and
Remark 3.4.2, p. 64. Here the realization uses the existing bounded
polynomial charts and their normed residue fields.
