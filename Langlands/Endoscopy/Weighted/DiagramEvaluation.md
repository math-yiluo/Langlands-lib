# Evaluating roots on the two signs

This construction supplies the geometric evaluations for the
[orientation off the parameter support](DiagramOrientation.md) in the
comparison of Mœglin–Waldspurger I.6.3(13).

`NormRoots` specifies the norm characters on degree one at all the
root-field embeddings. They kill the differential, are equivariant,
and take inverse values at embeddings interchanged by the sign
automorphism on a symmetric row. `rawCoroot` takes the coroot from the
corresponding symmetric or asymmetric part of the coroot system,
before the gauge is applied.

`Outside.extend` inverts the given evaluation on the second copy of
an asymmetric row. Thus opposition always inverts the evaluation, by
the sign automorphism on symmetric rows and by exchange of the copies
on asymmetric rows. Galois transport preserves the copy, so equivariance
follows from the equivariance at the original embeddings.

`evaluation` applies this construction to both roots and coroots and
raises each coroot to its specified integral multiplicity. The differential
conditions hold since they are preserved under inversion and integer
powers. `positive_coroot` identifies the result on positive embeddings
with the corresponding power of the coroot in the diagram inversion
product. On asymmetric rows positivity chooses exactly the copy that
implements the prescribed sign.
