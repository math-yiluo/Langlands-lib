# Proof of compact openness of the integral Lie lattice

The theorem `modelLatticeTopology` proves `ModelLatticeTopologyStatement`:
the image `modelLattice G F` of the integral Lie kernel is compact and open
in the rational Lie kernel.

The proof reads a rational tangent vector \(x\) as an \(R\)-linear functional
on the identity cotangent module through the linear equivalence
`Lie.kernelFunctional G F`. Choose generators \(s_1,\dots,s_n\) of this
finite \(R\)-module. Evaluation at them is an \(F\)-linear map
\(e\colon x\mapsto (x(s_i))_i\) to \(F^n\). It is injective, since two
functionals that agree on the generators agree on their span.

Write \(\mathcal O_F\) for the elements of \(F\) of valuation at most one.
The lattice is the inverse image \(e^{-1}(\mathcal O_F^n)\).

- For a vector coming from the integral Lie kernel, naturality of
  `Lie.kernelFunctional` along \(R\to F\) (`Lie.kernelFunctional_naturality`)
  writes its functional as an \(R\)-valued functional followed by \(R\to F\).
  Its values therefore have valuation at most one.
- Conversely, `lift_integral` starts from a vector whose values at the
  generators have valuation at most one. Since \(R\) is the valuation ring
  of \(F\) (`Valuation.Integers`), these values lie in the image of \(R\).
  The inverse image of this image under the functional is an
  \(R\)-submodule containing the generators, so it is the whole cotangent
  module. Restricting the codomain to the image and inverting the injective
  map \(R\to F\) gives an \(R\)-valued functional. The inverse of
  `Lie.kernelFunctional G R` turns it into an integral tangent vector, and
  naturality identifies its image in the rational Lie kernel with \(x\).

The lemma `closed_evaluation` shows that \(e\) is a closed embedding. The
injection into \(F^n\) makes the rational Lie kernel finite-dimensional. The
valuation of \(F\) has rank one, so `Valued.toNontriviallyNormedField` gives
\(F\) a nontrivially normed field structure whose uniformity is that of the
valuation; it induces the given topology, and \(F\) is complete for it. Over
such a field, an injective linear map from a finite-dimensional Hausdorff
topological vector space is a closed embedding
(`LinearMap.isClosedEmbedding_of_injective`).

Finally, \(\mathcal O_F\) is compact, being the closed ball of radius one
(`IsNonarchimedeanLocalField.isCompact_closedBall`), and open
(`Valuation.isOpen_integer`). Hence \(\mathcal O_F^n\) is compact and open
in \(F^n\), and so is its inverse image under the closed embedding \(e\).
