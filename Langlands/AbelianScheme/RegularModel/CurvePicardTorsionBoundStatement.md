# Picard torsion of proper curves and multicross singularities

Let \(p:Y\to\operatorname{Spec} k\) be proper with \(\dim Y\le 1\),
and let \(\ell\) be a prime invertible in \(k\).
`CurvePicardTorsionBoundStatement` asserts that
\(\operatorname{Pic}(Y)[\ell]\) is a finite-dimensional
\(\mathbb F_\ell\)-vector space of dimension at most
\[
\dim_k H^1(Y,\mathcal O_Y)+g_{\mathrm{geom}}(Y/k).
\]
The torsion subgroup is the subgroup of the additive form of `Y.Pic`
killed by \(\ell\), with its natural `ZMod ℓ`-module structure.

`curveGeometricGenus` is \(\dim_{\bar k} H^1(\widetilde Y,\mathcal O_{\widetilde
Y})\), where \(\widetilde Y\) is the normalization of the reduction of
\(Y_{\bar k}\). The Lean construction takes the relative normalization
in the smooth locus of that reduction. Its smooth locus contains the
generic points over the perfect field \(\bar k\) and has normal local
rings. On an affine open the integral closure in its total ring of
fractions is therefore the integral closure in the sections on the
smooth locus. The normalization is the disjoint union of the normal
geometric components. The zero-dimensional components have no
\(H^1\), so the dimension is the sum of the genera of the normalized
one-dimensional components.

When \(k\) is algebraically closed and \(Y\) is reduced, connected and of
dimension one, the proposition also asserts that equality holds
precisely when each point is smooth or multicross. At the generic points
the stalk map is formally smooth. At a closed multicross point
`IsMulticrossPoint` models the completed local ring by `multicrossRing`,
the subalgebra of a product of at least two copies of \(k[[t]]\)
whose constant coefficients agree. This is the wedge of formal discs.

The source is the Stacks Project, *Algebraic Curves*, version `ed88ff78`,
literature ID `stacks-project-ed88ff78-algebraic-curves`, SHA-256
`c4e3d4c0fc533a3d46ce07c1bd6ec49f03e02c131da30ed275ada4bc9f82c030`.
The locators are equation (16.0.1) and Definition 16.2 (tags 0C1U and 0C1W,
p. 34), Proposition 17.3 (tag 0C20, pp. 37–38), and Section 18
(tag 0CE0, pp. 38–40), in particular Lemma 18.6 (tag 0CE6, pp. 39–40).
