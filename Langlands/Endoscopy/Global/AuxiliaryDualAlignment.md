# Comparing inclusions on the original dual group

`Rigidity` and `PinnedExtension` isolate two matrix hypotheses for a
z-extension with a specified map on the dual tori. The former asserts
uniqueness of continuous injective extensions up to inner conjugation.
The latter asks for such an extension intertwining two splitting actions
after a conjugation of the target section.

The identity fibre of the original datum is identified with the original
dual group by `ZDual.sourceEquiv`. Restricting a `Lift` along the inverse
identification gives a continuous injective matrix homomorphism. Its torus
formula at an arbitrary compatible pair of tori follows from `move_torus`
applied to the given `OnTori` witness.

`align_matrix` assumes `Rigidity`. Factor the torus map to the original
group through the intermediate group, and apply the torus comparison both
to the prescribed lift and to the fixed common inclusion. Composition of
dual pullbacks is precomposition by the composite on cocharacters.
Undoing the two conjugations therefore gives two continuous injections with
exactly the same prescribed torus formula. Apply rigidity, then restore the
conjugations in their original order to align the composite with the fixed
inclusion on the entire original dual group.
