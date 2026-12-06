# Naturality of specialization at a finite place in the model coefficients

The pullback on cohomology along a morphism over a coefficient model is
natural in the sheaf on the model. This follows from naturality of the
cohomology pullback and of the inverse-image comparison for the two
projections to the model.

Let `X` be smooth and proper over the valuation ring of a finite place `v` of
a number field, and fix a commutative coefficient ring `R`. For a finite
locally constant étale sheaf of `R`-modules on `X` killed by a nonzero natural
number that is a unit in the valuation ring, the place specialization
isomorphism compares the cohomology of the global geometric generic fibre and
of the geometric closed fibre by three pullbacks. These are the pullback to the
completed geometric generic fibre, the inverse of restriction from the strict
model to that completed fibre, and restriction to the geometric closed fibre.
Naturality holds for each pullback and hence for the composite, with the
annihilators of the source and target sheaves allowed to differ.

`placeGeometricSpecializationNatIso` applies this to a diagram of finite
locally constant étale sheaves of `R`-modules on `X`, in which each object is
killed by a nonzero natural number that is a unit in the valuation ring; this
number may vary with the object. In each degree `n`, the comparisons form a
natural isomorphism between the degree-`n` cohomology diagrams of the two
geometric fibres.

For each `j`, the pullbacks by the `j`-th power of the closed-fibre Frobenius
form an endomorphism of the special fibre
cohomology diagram for any diagram of étale sheaves of `R`-modules on the place
model, in each degree. Their residue-action description expresses each
pullback as a pullback over the model, so the naturality in model coefficients
applies directly.
