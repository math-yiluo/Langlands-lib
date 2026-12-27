# Common tori and their action at the surviving twists

This construction for the character calculation in Waldspurger §5.4 obtains the two tori of `ShiftedClass.TorusPlacement` from the common refinement. It also restricts the original twisting automorphism to the ambient torus, before the correction at each surviving twist.

In `exists_originalPlacement`, regularity of the shifted toral point gives a maximal torus representing its Lie stabilizer in the small lower Levi. This Levi is a closed centralizer of a split torus in the larger lower group. The stabilizer is therefore maximal there as well, by `IsMaximalTorus.comp_torusCentralizer`. The unramified alignment identifies the larger group with the connected fixed group of the original automorphism. Its finite order allows `fixedTorusCentralizer` to give a maximal torus representing the ambient centralizer of the stabilizer.

`correctedPlacement` composes the ambient embedding with the integral conjugation for each surviving twist. Transport of the represented centralizer along this isomorphism proves the required centralizer property. Both tori are unchanged, and `corrected_into` shows that the map between them is unchanged too.

The original automorphism fixes the lower embedding. Thus the ambient embedding and its composite with the automorphism represent the same centralizer. Their comparison gives `torusAction`. To check the action after correction, `corrected_action` tests morphisms on geometric points of the smooth ambient group. The correcting element has the same effect on the torsion point as the given twist, and the adjoint action transforms by conjugation. Hence `torusAction_corrected` identifies the restricted action at each corrected embedding. It fixes the lower torus pointwise by `torusAction_fixed`.

With a torus and a morphism to it supplied for the adjoint coordinates, `correctedTwist` now constructs the torus data used to form the twisted complex. It imposes no further property on this morphism and does not construct the Weil parameter.
