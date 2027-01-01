# Coherence of the twisted centre on a real K-space

`kCentre` proves `KCentreStatement`, the geometric comparison in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, p. 16, with the change of pinning of I.1.2, p. 4.

`KSpace.comparison_point` projects a point of a base-changed group to the original group over the algebraic closure. Recovery of the comparison on points and naturality along the identification of the identity test with its projection give the frame map at the identity test. Applying this to the shift from the third component and projecting the product identifies the shift formula with `SpaceMaps.compose`. Injectivity of projection gives `shiftPoint_comp`.

The twisted intertwining equation `comparison_twist` allows `centralTransport` to supply the unique equivalence. For composition, rewrite the group map and shift by their composition laws and use `CentralFibre.Carries.comp`. On a repeated pinned component the resulting equivalence and its square induce the same function by `CentralFibre.Carries.unique`. Injectivity of the equivalence gives the identity pointwise.
