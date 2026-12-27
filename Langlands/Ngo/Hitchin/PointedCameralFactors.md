# The sum of the local Picard dimensions on the pointed chart

`PointedCameralFactorsStatement` applies the local calculation of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§3.7.5–3.8.3, to the comparison in §§4.8.2 and 4.9.1–4.9.5. It records the local terms on the pointed space used for §5.6.6. The dimension calculation makes sense on this space before restricting to the anisotropic open.

Start with a smooth proper geometrically connected curve, a reduced root datum in good characteristic and the indicated twisted cameral family. The group with dilation has a regular evaluation satisfying the root condition. Its line twist is smooth and affine. The parameter space represents the sections. The hypotheses include a Cartesian change of curve, the compatible map of regular bases and the pointed monodromy stratification on the changed curve.

At a geometric point $z$ of the pointed space, project both coordinates of the marking to the original split cover. The statement gives a normalized component through these coordinates, with the subgroup pair prescribed by the label of $z$. Adapted frames and the unit restriction give the fixed map $j$ for each indicated choice of lattice basis and enumerations. The local groups $Q_i$ present the Picard kernels for its restrictions to formal discs. Their index set $T$ consists precisely of the geometric points outside the regular open of the section. The chosen arcs also describe the cameral squares on these discs.

Write $m$ for `cameralDelta` at the image of $z$. Write $d_i$ for the order of the full root discriminant, $c_i$ for the conductor and $\delta_i$ for the Lie defect. Then

$$
\dim Q_i=\delta_i,\qquad
\sum_{i\in T}\dim Q_i=\dim\left(\prod_{i\in T}Q_i\right)=m,\qquad
2m=\sum_{i\in T}(d_i-c_i)=\#I\deg D-\sum_{i\in T}c_i .
$$

Here $I$ indexes all roots. The pointwise identity $2\delta_i+c_i=d_i$ makes the natural number subtraction exact. The degree formula uses integers. Only the last implication assumes `HasPicardDiscProduct` for $j$. It gives a smooth representative of the global stack kernel, isomorphic to this product and of dimension $m$. No claim about the affine rank of the group of classes is needed for these formulas.
