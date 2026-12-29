# Pure charts for groups with simply connected derived group

This is a realization result for the [pure charts](../../../Endoscopy/MW/PureFrame.md)
used to construct [frames](../Frame.md). The field has characteristic zero.
Suppose the composite from the simply connected cover of the derived group
to the ambient group itself exhibits the full derived subgroup.
`PureFamily.exists_chart` realizes any locally constant cocycle in the
cover by a pure chart with invertible covering map on the new component.
The transition formula uses the given cocycle, so it also specifies the
representative within its cohomology class.

The construction extends the argument for
[real pure charts](../../../Endoscopy/MW/RealPureChartProof.md).
For an arbitrary field in this setting the algebraic closure can be
infinite over the ground field. The cocycle takes value one at the identity.
By local constancy its fiber there contains the fixing subgroup of a finite
Galois extension. `finiteCocycle` applies
[finite recovery](../../../GroupScheme/GaloisCocycleFiniteRecovery.md) to
the values and makes a scheme cocycle on this finite cover. Evaluating
its refinement to the algebraic closure gives the original values.

Project the finite cocycle to the ambient group and form its inner twist.
The resulting group is connected reductive by finite Galois descent. The
local isomorphism refined to the algebraic closure induces an isomorphism
of the actual derived groups there by functoriality of the derived
subgroup and its compatibility with field extension. Reflection of
simple connectedness gives a simply connected derived group over the
original field. `component` takes this group as its own cover.

The induced isomorphism of derived groups over the closure gives the
required chart on the covers. Its compatibility with the projection is
checked on test points using the equivalences for base change. The
transition formula on the ambient group follows from the inner twist
and pointwise recovery. Applying the monic projection to the desired
transition formula on the cover reduces it to the one on the ambient
group.
