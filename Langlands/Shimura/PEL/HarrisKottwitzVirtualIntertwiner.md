# Unpolarized rational comparison with a regular reference

`VirtualReferenceIntertwinerStatement` compares a reference for the rational
entry of a triple with an arbitrary virtual datum of the same period at the
same place. Assume regularity of the rational entry and matching at all away
places. In an away frame of the second datum the action of $A$ must be the
left action and virtual Frobenius must be right multiplication by an adelic
conjugate of the away entry. The conclusion is an isomorphism in the rational
category from the reference to that datum intertwining both actions. There is
no condition on the pullback of the polarization.

This is a derived unpolarized comparison for the converse of R. Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS 5 (1992), Lemma 17.2,
pp. 435–436. Lemma 10.7, p. 406, motivates using the Tate comparison at
one prime. Here `VirtualReference.tate_match` supplies the reference frame
and invertibility is open within the simultaneous linear equations, allowing
rational approximation. No division condition is needed in addition to the
reference and matching hypotheses.

`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
