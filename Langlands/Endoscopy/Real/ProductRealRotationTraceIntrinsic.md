# The intrinsic transform on regular elliptic elements

`regularTransform` is a family of scalars on the full orthogonal group indexed by auxiliary signs. It applies the finite `rotationTransform` to the intrinsic entries with the alternating signs as origin. The index set for the summation consists of sign assignments with the same number of positive planes as that origin. The definition uses the weight, the group element and the auxiliary sign. It is independent of any choice of packet parametrization.

The transform is zero outside the regular chart locus. When the distinguished weight vanishes it is invariant under full orthogonal conjugation and measurable on the negative coset in a bicontinuous rotation model. Both assertions follow term by term from the corresponding properties of `regularEntry`.

## Factored comparison

Assume positive rank parameter $m$, a stable source in the sense of `Chamber.StableSource`, and a realization in a signed chart at simple compact coordinates. `Chamber.StableSource.factoredComparison_iff_regularTransform` says that a proposed array satisfies `Chamber.FactoredComparison` precisely when it is `regularTransform` at the shifted chamber weight. This holds for every family of auxiliary characters of the splitting cohomology group.

The stable source gives vanishing of the distinguished shifted weight. Use `regularEntry_eq` in the realizing chart and `chart_signature` to compare its signs with the alternating ones. `twistedEntry_transform` computes the transform as a real sum, using representatives of the real stabilizer. The conjugate coordinates agree on the ordinary planes, so `EllipticSliced.compare_sums` converts this to the related sum for any section. Apply `StableSource.factoredComparison_iff` and existence of a section for each auxiliary sign. This is a comparison with the specified finite factor formula. It gives no identification of that formula with normalized transfer for an arbitrary parameter.

## Recovering individual entries

Given orthogonal blocks, an ordered presentation and bijectivity of the support signs on the oriented classes, `regularTransform_eq_alternating` rewrites the transform in those classes by `alternatingTransform_component`. Inverting by `recoverTrace_transform` returns `regularEntry` at the support signs of each class, even off the locus where both sides vanish.
