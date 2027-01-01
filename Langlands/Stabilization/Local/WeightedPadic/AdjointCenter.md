# Separating the center in adjoint descent

For a connected reductive group over the given characteristic-zero local field, `Datum.split` identifies the full rational Lie algebra with the product of its center and derived ideal. This uses `centerProdDerivedEquiv`, the central radical theorem and the module topology. The center is fixed pointwise. The lemma `center_fixed` in [NullTripleProof](../../../Endoscopy/LieTrace/NullTripleProof.md) shows this. The element centralizer of a central tangent vector has full tangent space and hence equals the ambient group by smoothness and connectedness.

## Regularity and the product

Adding a central element preserves the rational stabilizer. The translating element lies in the Lie algebra of the maximal torus representing the original regular centralizer, by `RegularCartan.mem_range_iff_lie_eq_zero`. Thus the translated vector is toral with abelian rational stabilizer. `AbelianToral.regular` proves regularity, and the negative translation gives the converse. The same criterion applies to nonzero scalar multiples. Consequently the scalar reindexing allowed in `Datum.RegularForm` gives exactly the orbit criterion `Kernel` on the derived algebra. `Datum.full_density` now follows from `product_density` with trivial action on the center.

## Returning to the derived algebra

`Datum.nilpotent_mem` shows that a derived vector with nilpotent adjoint endomorphism belongs to `Datum.cone`. For a nonzero vector, nilpotence passes to the derived part, where the Killing form is nondegenerate. The lemma `triple_of_derived` in `NullTripleProof` applies Jacobson–Morozov to obtain a rational triple. `LieTrace.sl2Dilation` conjugates the vector to every nonzero square multiple. Evaluating any continuous scalar invariant and letting the scalar tend to zero in the punctured field proves the claim. The zero vector satisfies the condition directly.

For positive derived dimension, `Datum.reduce` multiplies the given test by a compact clopen central cutoff equal to one at zero. This test on the full algebra still belongs to the regular kernel. Its support misses every point with nilpotent adjoint endomorphism because the central component contributes zero to the bracket. Pairing with the distribution obtained by restriction to the zero central fiber recovers the original value.

In dimension zero the derived space is a singleton. Almost-everywhere regularity on the full algebra gives a regular vector whose derived component is regular by central translation. Its derived orbit is the whole singleton, so the original kernel condition already annihilates every covariant form.
