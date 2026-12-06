# Product weights on a finite product of compact spaces

Let \(X_j\) (\(j\) in a finite index type) be compact Hausdorff spaces with Borel
probability measures \(\mu_j\) that charge every nonempty open set, and let
\(D_j \subseteq C(X_j,\mathbb C)\) be uniformly dense sets of weights. The
module defines

- `productWeight u`, the continuous function
  \(x \mapsto \prod_j u_j(x_j)\) on \(\prod_j X_j\);
- `productWeightSpan D`, the complex span of all `productWeight u` with
  \(u_j \in D_j\) for every \(j\).

`exists_productBump` states that every neighbourhood \(U\) of a point \(x_0\)
of the product carries a weight \(a\) in the uniform closure of
`productWeightSpan D` that vanishes outside \(U\) and satisfies
\(\int a\, d\mu = 1\) and \(\int |a|\, d\mu = 1\), where
\(\mu = \prod_j \mu_j\) is the product measure (`Measure.pi`). This is the
hypothesis on weights in
`Langlands.CompactWeightFiniteIdentity.CompactWeightFiniteIdentityStatement`.

`ProductWeightFiniteIdentityStatement μ D x₀ act 𝒱` is the resulting
reproduction statement. Assume the \(\mu_j\) are probability measures charging
open sets, the \(D_j\) are dense, \(\mathrm{act} : Y \times \prod_j X_j \to Y\)
satisfies \(\mathrm{act}(y, x_0) = y\), and \(\mathcal V\) is a
finite-dimensional space of complex functions on \(Y\). Assume further that
\(\mathcal V\) contains \(y \mapsto s(\mathrm{act}(y,x))\) for all
\(s \in \mathcal V\) and all \(x\), and that every
\(x \mapsto s(\mathrm{act}(y,x))\) is continuous. Then some \(b\) in
`productWeightSpan D` satisfies
\[
  \int_{\prod_j X_j} b(x)\, s(\mathrm{act}(y,x))\, d\mu(x) = s(y)
  \qquad (s \in \mathcal V,\ y \in Y).
\]
`productWeightFiniteIdentity` proves it when every \(X_j\) is also second
countable, so that the product measure is a Borel measure on the product.

The intended application takes for \(X_j\) the compact subgroups of the
archimedean diagonal blocks of a block Levi subgroup of a general linear group,
and for \(D_j\) the weights whose left translates span a finite-dimensional
space. On a product of compact groups this is the elementary part of the
Peter–Weyl theorem: the identity of a finite-dimensional continuous
representation is given by integration against a finite combination of products
of matrix coefficients of the factors.

## Proof

A neighbourhood of \(x_0\) in the product topology contains a box
\(\prod_j t_j\) with \(t_j\) a neighbourhood of \(x_{0,j}\) (`nhds_pi`,
`Filter.mem_pi'`). For each \(j\), Urysohn's lemma gives a nonnegative
continuous \(a_j\) vanishing outside \(t_j\) and normalized to
\(\int a_j\, d\mu_j = \int |a_j|\, d\mu_j = 1\)
(`CompactSmoothAverage.exists_normalized_weight`). The product
\(a = \prod_j a_j(x_j)\) vanishes outside the box. Fubini for a product of
functions of separate variables (`integral_fintype_prod_eq_prod`) gives
\(\int a\, d\mu = \prod_j \int a_j\, d\mu_j = 1\), and the same holds for
\(|a| = \prod_j |a_j(x_j)|\).

The map \(u \mapsto \prod_j u_j(x_j)\) from \(\prod_j C(X_j,\mathbb C)\) to
\(C(\prod_j X_j, \mathbb C)\) is continuous for the uniform topologies: it is a
finite product of precompositions with the coordinate projections. The family
\((a_j)\) lies in the closure of \(\prod_j D_j\), which is everything because
each \(D_j\) is dense (`dense_pi`). So its image \(a\) lies in the closure of
the image of \(\prod_j D_j\), which is contained in `productWeightSpan D`.

The reproduction statement then follows from
`CompactWeightFiniteIdentity.compactWeightFiniteIdentity` applied to the
product measure. The product of probability measures is a probability measure,
and a finite product of second-countable Borel spaces is Borel for the product
\(\sigma\)-algebra.
