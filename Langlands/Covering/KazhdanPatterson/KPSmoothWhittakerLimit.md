# The Whittaker coefficient and the prescribed residue

`kpSmoothWhittakerLimit` combines `kpSmoothEisensteinBounds` and `regularOffDivisors_whittakerDomain` for a given scalar continuation and residue. Write `W` for the Borel Whittaker coefficient at the identity. For a smooth section `f`, the function `z ↦ W(Eis z f)` satisfies `RegularOffDivisors` on the common domain `U`. With

\[
 N(z)=\left(\prod_{i<j}\Lambda_{ij}\bigl(n(z_i-z_j)\bigr)\right)^{-1},
\]

its product with `N` tends to `W(θ f)` at zero through points of `U` where all displayed factors are analytic. These are precisely the factors used in `IsKPExceptionalResidue`. Meromorphy of the factors and density of `U` give a nontrivial residue filter by `neBot_nhdsWithin_kpExceptionalResidueDomain`.

In rank zero the product is empty and the parameter space is a subsingleton. Uniqueness of pointwise limits identifies every `Eis z f` with `θ f`, so both assertions follow from constancy.

In positive rank use the assumed continuity of `θ f` and the proved continuity of `Eis z f` for `z ∈ U`. Rational invariance follows from `kpEisensteinContinuation_rationalInvariant` and `kpExceptionalResidueRationalInvariance`. As in `KPEisensteinWhittakerUniformReduction`, choose a compatible continuous lift and covolume-one measure. `borelWhittakerCoefficient_eq_patternIntegral` identifies both coefficients with domain integrals. The compact bounds follow from the residue hypothesis on all smooth sections. Apply the integral lemma and transfer its local representatives and limit using the equalities on `U` and at the residue.
