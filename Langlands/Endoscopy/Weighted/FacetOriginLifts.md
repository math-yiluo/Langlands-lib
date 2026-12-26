# Simultaneous lifts at the origin of a chart

`OriginLiftExistenceStatement` asks for `Chart.OriginLifts` for a chart `C` and a split chart `S` normalized by the same words. It uses the good characteristic and rank hypotheses of `OriginModelExistenceStatement` in [FacetOriginReduction](FacetOriginReduction.md). This is an internal sufficient condition for constructing the model of [FacetOriginModel](FacetOriginModel.md). The theorem `originModelExistence_of_lifts` proves the implication from this condition and [SeparableLatticeStabilizerStatement](SeparableLatticeStabilizer.md). Neither input is proved here.

## What must lift

Write $K$ for the separable closure of the local field, $O$ for its valuation ring and $\kappa$ for the residue field of $O$. The tame frame identifies $\kappa$ with $\bar k$. For an integral model $M$ of the base change of `C.G` to $K$, `Chart.genericVector` maps the actual Lie module of $M$ into the geometric Lie algebra of `C.G` using `M.lieMap` and the Lie base change equivalence.

The integral group of $M$ must descend to a reductive group over the integers of the local field. Its points and tangent vectors with coefficients in $\kappa$ must have identifications with the geometric points and tangent vectors of `S.G`. The tangent identification is additive, semilinear through the frame and equivariant for the point identification. `OriginLifts` imposes three further conditions.

* For each multiplicative function from the additive character lattice to $O$ sending zero to one, there is an integral section whose two images are torus points with the prescribed generic and reduced character values. Such a function has unit values by evaluation on opposite characters.
* Every integral toral direction, a $\mathbb Z$-linear map from the character lattice to $O$, lifts to an integral tangent vector giving the corresponding toral directions on both sides. `toralImage` applies the chosen coefficient map to the values of the direction.
* Each root vector of `C` lifts to an integral tangent vector reducing to the root vector of `S` at the same index.

These conditions isolate the comparisons one would need from a common split model with compatible torus and root vectors. They do not require an integral basis or a characterization of all integral sections.

## From individual lifts to a Lie lattice

Reductive descent gives smoothness by base change and transport across the supplied isomorphism. `specialVector` applies coefficient reduction followed by the tangent identification. `lift` adds a lift of the toral direction to a linear combination of the root lifts with coefficients in $O$. The two expansions follow from the scalar formulas for `genericVector` and `specialVector` and the two charts' root expansions.

The submodule `bounded` consists of those vectors in the integral Lie module whose generic chart coordinates lie in $O$. This condition is `C.splitBound 0 0` by the additive valuation test. Every geometric tangent of `S` is the image of some element of this submodule. Indeed, expand the tangent, lift its toral part along the surjective residue map using projectivity of the character lattice over $\mathbb Z$, and choose a preimage of each root coordinate. Apply `lift` to these coefficients.

For any integral tangent vector, subtract a bounded vector with the same special image. Injectivity of the tangent identification places this difference in the kernel of `M.lieReduction`. By `IntegralModel.ker_lieReduction` that kernel is the maximal ideal times the Lie module. Smoothness gives a finite Lie module, so Nakayama's lemma shows that `bounded` is the whole module. Conversely `lift_of_bound` lifts any vector satisfying the coordinate bounds by regarding its coordinates as elements of $O$. This proves `lattice`. The same lift has the prescribed special image whenever the coordinates reduce as specified by `TameFrame.ReducesCoords`. Injectivity of `M.lieMap` gives this conclusion for every lift.

## Points and adjoint actions

`special` identifies the sections of the actual special fibre with residue coefficient points via `sectionsCoeffEquiv` and `Lie.affineBaseChangeEquiv`, then applies the point comparison. Projecting to the first factor of the pullback proves that reduction of sections agrees with coefficient reduction. For an integral torus point, use its character values to form the multiplicative function in the torus condition. The resulting generic point agrees with the given one because characters separate points of the split torus.

`genericVector_adjoint` uses `IntegralModel.lieMap_adjoint` and compatibility of the Lie base change equivalence with adjoint action. `specialVector_adjoint` uses naturality in the coefficients and the assumed equivariance on residue points. Apply these identities to an integral lift and its translate to obtain `adjoint_reduction`. Finally `mem_integralPoints` transports both lattice memberships in the intrinsic stabilizer criterion through the same Lie base change equivalence. `originModel` assembles the fields of `Chart.OriginModel`.
