# Comparison of marked components across strata

These lemmas give the topological part of the finite étale test argument for `StratifiedMonodromyStatement`. The component set of a section consists of the components through its values in the residue field fibres.

In a smooth proper family each fibre is Noetherian and normal. Its irreducible components are clopen, so its connected components are irreducible. Restriction to an open containing the section preserves the component set by intersection, since a nonempty open in an irreducible component stays connected. This proves `open_component`.

In `closed_component` the component set is the inverse image of the range of the induced section of the Stein factor. Indeed, in each fibre the generic point of the marked irreducible component specializes to every point of it. Incomparability for the integral map from the Stein factor to the base forces their images in that factor to coincide. Conversely the fibre of the first map of the Stein factorization over the section value is connected and contains the original section value. The section of the separated integral map has closed range.

`component_compare` combines restriction with base change for the component set. `component_mono` tests a second compatible section for membership. The locus downstairs is open by openness for flat families of finite presentation with geometrically reduced fibres, applied to a smooth family. Its inverse image upstairs equals the closed membership locus in the smooth proper family.

Each inverse image of a stratum is connected since it maps homeomorphically to an integral scheme by a finite radicial surjection. In `propagate`, an open containing a point of a lower stratum meets the higher stratum by the frontier condition. Pulling back to the latter's inverse image gives a nonempty clopen subset, hence the entire inverse image.
