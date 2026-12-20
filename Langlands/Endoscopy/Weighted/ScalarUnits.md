# The weighted unit under extension of integral models

For a `LeviExtension` $E$ between pairs over $F$ and $K$, `E.lie` is the
additive map on the Lie spaces of the ambient groups obtained by extending
the coefficients of the dual-number point and applying the differential
of the ambient identification. This construction uses the tangent kernel
model of `RationalLie.Space`.

`LeviExtension.lie_smul` intertwines the two rational adjoint actions via
`E.point`. The coefficient point of the extended section is computed by
`AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom` and the pullback
comparison. After applying `Lie.kernelBaseChangeLinearEquiv`, compatibility
for field extension reduces to `adjoint_naturality`. Compatibility for the
ambient isomorphism follows from `SplitExistence.targetMapLinear_adjoint`.

Suppose $F,K$ are nonarchimedean local fields with compatible maps of the
valuation rings and fields and $\operatorname{ord}_K(x)=\operatorname{ord}_F(x)$
for $x\in F$. Let the upper integral model be isomorphic to the base change
of the lower one along the specified ambient identification. Then

* `point_integral_iff` identifies the downstairs integral subgroup with the
  inverse image of the upstairs one under `E.point`.
* `lie_lattice_iff` identifies the lower Lie lattice with the inverse image
  of the upper one under `E.lie`.

Indeed, nonnegative order characterizes the valuation ring, so the intersection
of the upper valuation ring with the lower field is the lower valuation ring.
Apply `IntegralModel.mem_integralPoints_rationalExtend_iff` and
`IntegralModel.baseChangeMap_mem_lieLattice_iff`, respectively. Both integral
structures are preserved by the model isomorphism and its inverse. For the Lie
lattice this follows from `Hom.map_lieLattice_le` and cancellation of the two
differentials.

For two local Lie families with the same datum, action, Levi subset and real
frame, assume `TorusAlignment` and that the upper orbit representative is the
image under `E.lie` of the lower one. `TorusAlignment.weightedUnit_extend`
gives equality of the weighted units at the classes of $g$ and `E.point g`
for every lower group element $g$. Apply `TorusAlignment.weightedUnit_eq`.
Equivariance identifies the inverse translate upstairs with the extension of
the inverse translate downstairs, so `lie_lattice_iff` supplies precisely the
required indicator comparison.
