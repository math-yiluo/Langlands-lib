# Hyperplane incidence for complex projective points

`mem_range_complexProjectiveHyperplane_iff` identifies the image on complex points of the hyperplane defined by \(\sum_i c_i X_i\), with \(c_k\ne 0\), as the zero locus of its equation in normalized projective coordinates. The polynomial Proj model detects incidence by the homogeneous prime of the rational point. A map from \(\operatorname{Spec}\mathbf C\) with image in the range of a closed immersion lifts along that immersion because its source is reduced.

`ProjectiveHyperplaneAnalyticIncidenceStatement` gives a hyperplane through any point of \(\mathbf P^{n+1}(\mathbf C)\). For a point written in coordinates \(v\) with \(v_j=1\), choose \(k\ne j\) and take the form \(X_k-v_kX_j\). Its coefficient at \(k\) is one and its evaluation at \(v\) is zero. This supplies the hyperplane through the specified point in [Serre, *Géométrie algébrique et géométrie analytique*, no. 16, Lemma 8](https://www.numdam.org/item/AIF_1956__6__1_0/).
