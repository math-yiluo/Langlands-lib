# Assembling the product prescription over one field

`CM.Realization.prescribed` and `CM.Family.single` give a sufficient
criterion for the prescription in `ProductGlobalization`. They separate
the construction of local rows and the formal properties of the sum from
the automorphic and endoscopic requirements.

## Inputs

Fix a family of CM fields as in `ProductCMPreparation`. At an admissible
scale let `A` be a preparation for this family. A `CM.Realization A H`
supplies the symplectic Satake values, cuspidal labels in the setting `H`,
and their exact localizations `A.real` and `A.finite`. Each label must
realize those local classes, be self-dual, and belong to the simple image
for its assigned determinant. `Realization.Compatible` requires realization
of the central tests on the full list of labels, membership of the global
sum in the product image, and membership of the explicit finite sums in
the corresponding local images. The images use the given discriminant
parameter $\delta$ and the product determinant. Real group identifications
at $\delta$ are additional data.

## The lift at one scale

`Realization.lift` takes these labels, the determinants of `ProductCMRows`
and the union of the CM ramification sets. The sign computation at infinity,
quadraticity, triviality on symplectic indices and nontriviality of the
product in orthogonal dimension two come from the same module. In the
last case the discrete series condition is supplied by the distinguished
parameter. `Family.finiteCondition` gives the required finite ramification
bound. Mapping a multiset twice gives `Realization.atFinite`, so that the
finite image assumption applies to the actual localization.

`Realization.weights` uses `Preparation.real_eq` and `model_iff` to
obtain the matrix models at every real place. At the distinguished place
they determine the initial parameter. At each other real place admissibility
gives a discrete sum with the desired central character at the scaled weights.
`AtWeights.eq_of_discrete` identifies the localization with this sum.

Two elementary observations finish the proof.

* `Shape.smaller` uses one symplectic plane and one orthogonal row to bound
  the total degree below by three. Each individual rank is at most two.
* `Lift.degree_elliptic` uses `GlobalGL.degree_localize` at the distinguished
  place. Repeated global blocks would give repeated localized blocks, so
  distinctness descends by `Multiset.Nodup.of_map`. The supplied self-duality
  fixes each block under duality. Every Arthur factor has dimension one by
  `generic_assemble`.

## Uniform prescription

`CM.Family.single` keeps the fields, discriminant and charts fixed. It assumes
the sign condition on each compact torus test. For base degree greater than
one, it assumes that at every sufficiently large admissible scale each
preparation admits a compatible realization. Balance gives a preparation
by `Family.prepare`, so the preceding construction gives the required
`SingleFieldStatement`. Establishing the realization and image hypotheses
for a concrete automorphic setting remains necessary.
