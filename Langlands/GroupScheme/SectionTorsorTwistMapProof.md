# Descent of arrows on balanced products

`sectionTorsorTwistMap` proves the lifting property for arrows in the
object construction of Ngô §2.2. For each presentation recover the
diagonal quotient for the inverse commuting action. Indeed, applying
balance to \(h^{-1}\) and \(hr\) gives precisely diagonal invariance.
The pair isomorphism is part of the presentation.

An arrow of quotient objects preserves the value of the equivariant
map. The two evaluated section operators therefore coincide, and
equivariance of the torsor arrow implies compatibility with the inverse
actions. Apply `TwistedTorsor.map` to both torsor arrows. Its formula
on lifts proves that the descended equivariant maps agree under this
arrow. Testing on the same lifts proves uniqueness.

`SectionTorsorTwist.map_id` and `map_comp` use uniqueness to prove the
identity and composition laws. `SectionTorsorTwist.bifunctor` packages
any choice of presentations as a functor from the product of the torsor
groupoid and the full groupoid `ParameterFiber` to `ParameterFiber`.
