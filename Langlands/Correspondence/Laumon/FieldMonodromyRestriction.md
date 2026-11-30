# Field monodromy and restriction to an extension field

For a field extension `L/K` with a common separable closure `Ω`, pulling back a
lisse sheaf from `Spec K` to `Spec L` restricts its monodromy along
`Ω ≃ₐ[L] Ω → Ω ≃ₐ[K] Ω`. This is the functoriality of the identification of
field fundamental groups with absolute Galois groups (Stacks Project, Tags
0BNE and 0BND). Laumon (1987), (2.2.1), pp. 155–156, uses the restriction
along the generic-point morphism of a henselian trait to describe local
monodromy on a curve.

`fieldMonodromyRestrictionEquiv` applies `fieldMonodromyBaseChange` to the
identity embedding of `Ω`. For an automorphism `σ` of `Ω` over `L`, the
compatible automorphism over `K` is `σ.restrictScalars K`, since both act by
the same map on `Ω`. The inverse of the base-change stalk equivalence therefore
intertwines the monodromy of the pulled-back sheaf with the restricted action
on the original stalk.

For a lisse sheaf `F` on `Y` and a morphism `g : Spec K → Y`,
`fieldMonodromyCompRestrictionEquiv` first identifies pullback along
`Spec L → Spec K → Y` with iterated pullback using `adicUpperStarComp` and
`fieldMonodromyFunctor`. It then applies `fieldMonodromyRestrictionEquiv` to
the pullback of `F` to `Spec K`.
