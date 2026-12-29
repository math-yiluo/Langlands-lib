# Regularity of continuous actions of order two

For a real reductive group $R$ on $G$, `groupDifferential R f` is the manifold derivative at the identity in exponential coordinates. This construction removes the need to check smoothness and preservation of regular elements separately when verifying `Frame.MarkingAction`.

A continuous endomorphism $\sigma$ of $G$ is smooth in these coordinates. Indeed the composite with `R.toUnits` is a continuous homomorphism into the units of a finite dimensional real algebra. Apply `finiteDimensionalUnitHomSmooth`, then pass back from the ambient algebra using the smooth realization criterion `contMDiff_from_realization` from `GlobalCharacterTraceClass`.

Write $D$ for the differential of $\sigma$ at the identity. `groupDifferential_adjoint` proves

$$
D\operatorname{Ad}(g)=\operatorname{Ad}(\sigma(g))D.
$$

The proof differentiates the homomorphism identity for conjugation using the chain rule at the identity and `groupTangentConjugation_eq_adjoint`. For an involution, the same chain rule applied to its square gives $D^2=1$. Thus the two adjoint endomorphisms are conjugate by a linear equivalence. They have equal characteristic polynomials and hence equal Weyl discriminants. The coefficient index defining the discriminant is the same on both sides since the realization $R$ is fixed.

For an action of $\mathbb Z^\times$ the element $-1$ acts by an involution. Consequently `Frame.MarkingAction.of_continuous` takes just continuity of this automorphism and `Frame.PreservesMarking`. It imposes no conditions on the image of the maximal compact subgroup.
