# Central derivatives of local conjugation averages

`exists_local_central_average` isolates the localization argument for the central identity in Wallach, *Real Reductive Groups I* (1988), §§7.4.4–6, printed pp. 245–247. It assumes that conjugators carrying nearby points into a given compact set lie in a common compact set. The average here uses Haar measure on the group.

The proof first intertwines the enveloping action on a conjugated test with the adjoint action. Enveloping algebra induction reduces this to left and right translations of directional derivatives, using tensor induction on the generators. For a central element the adjoint action is trivial by inner type.

Multiply the conjugated test by a smooth cutoff in the conjugator. The resulting product test has support in the image of the product of two compact supports under the inverse change of variables. Integral exchange for the enveloping action then gives a test representing the cutoff average whose central derivative is the cutoff average of the derived test.

Choose the cutoff equal to one on the compact set of conjugators for the union of the two test supports. Near the given point both averages therefore agree with the corresponding full Haar averages. Left invariance of Haar measure makes the representing test conjugation invariant there.
