# Entire dependence of compact-picture operators

`InductionEntireStatement` concerns the ordinary normalized induction underlying
the real twisted weighted characters in Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, volume 1, V.1.2, pp. 468–471. It is a derived
operator lemma. We use a parabolic pair `P` of a real reductive group and a
Hilbert representation `σ` of its zero Levi subgroup. For every complex exponent
`ν`, `InducedTrace.action P σ ν` acts on the induction space at zero via the
identity on the ambient compact-picture Hilbert space.

* Its restriction to the maximal compact subgroup equals the restriction of
  normalized induction at zero.
* For each group element the operator is entire in `ν` in the operator norm.
* The same holds after integration against any continuous compactly supported
  scalar test with respect to any Borel measure finite on compact sets.

The origin is the compact multiplication identity of `InductionMultiplication`,
used for scalar coefficients in `InducedExponentCoefficients`. The exponential
of the negative exponent evaluated at the Iwasawa height of `g⁻¹ k` varies
analytically in the sup norm on the product of a compact set of `g` and the
maximal compact subgroup. Integrating the multiplication operators applied to
the action at zero uses a bounded linear map from this function space. This
argument requires only a continuous Hilbert representation of the zero Levi.
It addresses the inducing action and makes no assertion on intertwining weights.
