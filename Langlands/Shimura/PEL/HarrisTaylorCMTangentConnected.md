# Connected presentation of the Harris CM first-order fibres

Harris–Taylor define the moduli classes over a connected base with a chosen geometric point and use a product over components for general locally Noetherian bases. These classes are the starting point for the first-order deformation problem. See *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, printed pp. 90–91 (PDF pp. 98–99).

`disconnectedClassTowerConnectedIso_naturality` shows that restricting classes and passing to the connected presentation commute for a morphism between connected admissible bases. Connectedness identifies the image component with the sole component of the target. Its inclusion square yields the pullback identity by functoriality of `unpointedClassTowerPullback`.

The spectrum of `κ ⊕ κᵏ` is connected because the projection to `κ` has square-zero kernel and the induced map from `Spec κ` is surjective on points. `firstOrderTestConnected` uses this fact and the Library's dual abelian scheme theorems to equip the existing test with connected admissibility. `firstOrderTestConnectedPoint` and `firstOrderTestConnectedMap` keep the existing scheme morphisms of the closed point and of any linear coefficient map.

`tangentFibreConnectedEquiv` restricts the comparison on classes to the fibre over the specified residue class. `tangentFibreConnectedEquiv_natural` identifies the image of the tangent map with pullback in the connected presentation. The residue-field equivalence `cmFieldClassConnectedEquiv` takes the component of the closed point, as in `cmFieldModuliActionClass`.
