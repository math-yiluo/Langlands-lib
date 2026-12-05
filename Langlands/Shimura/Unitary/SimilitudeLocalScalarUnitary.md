# Scalar and unitary factors of local similitudes

Fix a finite place \(p\) of \(\mathbf Q\), let \(F=\mathbf Q_p\), and write
\(G(F)\) and \(U(F)\) for the similitude and unitary points of a central simple
unitary datum. The map `unitaryLocalInclusion` embeds the actual scheme
points \(U(F)\) in \(G(F)\) as the kernel of the multiplier \(\nu\).
The closed immersion of the group schemes induces a closed embedding on
points, using the affine point comparison with the tensor-algebra model
of \(G(F)\).

The central scalar \(s(a)\) has multiplier \(a^2\).
`localScalarUnitaryProduct` sends \((a,u)\) to \(s(a)u\), using the
unitary point equivalence to identify the second factor in the tensor
algebra. The range criterion in `SimilitudeScalarProduct` identifies its
image with \(\nu^{-1}((F^\times)^2)\). The local-field power-subgroup
theorems give openness and finite index of the squares because \(F\) has
characteristic zero. The multiplier is continuous, so its preimage is
open. The preimage is normal and has finite index as a subgroup of
\(G(F)\).

The scalar map is continuous by continuity of the scalar algebra map on
units and of squaring. The product is then continuous by the closed
embedding of \(U(F)\). The source is locally compact and second countable,
hence sigma compact. For \(G(F)\) the proof uses the finite-dimensional
tensor-algebra coordinates, and for \(U(F)\) it uses the closed embedding.
The image is an open subgroup of the locally compact Hausdorff group
\(G(F)\). The group open mapping theorem gives openness onto this
subgroup and therefore into \(G(F)\).

The multiplier-square identity is the local form of Clozel's scalar-torus
calculation between (5.13) and (5.14), used in the proof of Lemme 5.8.
The open map and finite-index conclusions follow from that identity and
the local-field and topological group results above. [Clozel,
*Représentations galoisiennes associées aux représentations automorphes
autoduales de \(GL(n)\)*, §5.2, pp. 136–137](https://www.numdam.org/articles/10.1007/BF02699257/).
