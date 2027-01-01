# Rational matching for an endoscopic Levi embedding

`Langlands.Endoscopy.MW.LeviCorrespondenceStatement` combines the
geometric and rational comparisons for Mœglin and Waldspurger, volume 1,
I.3.3, page 60 after (1), using the domain of $D$ in I.1.8, page 12.
Work in characteristic zero with finite geometric outer order. Fix a
source Levi space, an endoscopic parabolic pair and an embedding square
of two realized geometric norms.

`LeviNorm.Correspondence` retains these realizations and the geometric
embedding. At each Galois-fixed point of the smaller endoscopic space it
provides a rational chart there and one at the image. The identity gives
a rational Levi origin in these coordinates. The embedding in any
restrictions of the two spaces to fixed points acts in these charts by
the endoscopic Levi inclusion.

`LeviNorm.Comparison` records the following properties in those charts.
Both diagrams descend, they are aligned, the endoscopic inclusion is
injective on rational points and geometric matching is preserved. A
rational pair in $D(M')$ maps to a pair in $D(G')$ exactly when the
source image is strongly regular in the ambient group. Relevance passes
to the ambient group, allowing a change of the witnessing pair.

Fix a semisimple endoscopic Levi point $\delta$. Its image matches a
rational ambient point exactly when that point is strongly regular and
rationally conjugate to the image of a Levi match of the same $\delta$.
For a point already in the source Levi which is ambient strongly regular
and satisfies `CentralSplitStabilizer`, one may take the conjugator in
the rational normalizer of the twisted Levi. The split-torus condition
concerns the point. `BlockCorrespondence` illustrates the two domain
restrictions in identity endoscopy.
