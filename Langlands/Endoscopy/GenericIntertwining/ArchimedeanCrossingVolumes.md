# The two products in the split Whittaker comparison

Consider the split gallery calculation for AGIKMS v3, Theorem 1.8.1, using the normalization of §1.7 and the reduction in §§2.1–2.3. Write $C$ for the directions separating the base chamber and the chamber of the compact label $j$. `RootSpectrum.CrossingVolumes` records numbers $d_\alpha\geq 0$ and requires the `ReferenceVolume` calculation of `ArchimedeanReferenceVolume` only for $\alpha\in C$. The chart used for each calculation may be chosen independently. Define

$$
  V=\prod_{\alpha\in C}d_\alpha,\qquad K=\prod_{\alpha\in C}k_\alpha,
$$

where $k_\alpha\in\mathbb C^\times$ multiplies the pinned spectral factor in the normalized operator. These are `CrossingVolumes.product` and `constantProduct` respectively. `CrossingVolumes.unit` takes the unit volume tests as input and gives $V=1$ by `product_unit`.

Each crossing is a root direction. For split walls with nonzero common scale, `SplitWalls.scale_eq` thus gives $q_\alpha=d_\alpha$ on $C$, where $q_\alpha$ is the scale of the integration measure relative to the chosen root basis measure. Multiplication gives `product_eq`.

For the comparison, assume a split presentation, cuspidal Jacquet existence, an inducing datum and a Levi symmetry for $j$. Substitution in `SplitPresentation.comparison_constants` gives `CrossingVolumes.comparison` with scalar $V/K$. If each $k_\alpha$ on $C$ has norm one, then $V=K$ is equivalent to $V=1$ and $K=1$. Indeed, $V$ is a product of nonnegative reals, hence is its own norm viewed in $\mathbb C$, while $K$ has norm one by multiplicativity.

For an integral normalization and the indicated entire Jacquet families, `whittaker_iff` and `exceptional_iff` now give precisely these two product conditions for the respective equations, using `ArchimedeanSplitConstants`. The second equation uses the translated source family at a label $\varepsilon$ in the base chamber, with its carrying hypothesis. The phase condition concerns the full product. The results do not identify the multipliers with any particular Langlands factors or assume that each individual multiplier is one.
