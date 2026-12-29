# Proof of equivalence and the automorphism kernel for Levi pairs

`Langlands.Endoscopy.MW.pairEquivalence` proves `PairEquivalenceStatement`.
The argument unpacks the equivalence conditions of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.2, pp. 58–59,
and the normalizer description in I.3.1 (8), pp. 54–55.

Conjugation carries one subgroup onto another precisely when membership
in the first is equivalent to membership of the conjugate in the second.
Such an isomorphism also identifies the centers, by transporting all
commutation relations and using surjectivity to test the whole target.
Consequently the condition on the parameters is equivalent to transport
of their central cosets. One direction cancels a central factor and the
other evaluates the coset condition at the source parameter. Thus the
simultaneous stabilizer consists exactly of self-equivalences. The
identity belongs to this stabilizer. Inversion and composition transport
both subgroups and cosets, proving the equivalence relation.

For an element of the Levi L-group, divide on the right by the value of
the section of the endoscopic subgroup at the same Weil projection.
The quotient belongs to the dual Levi. Both factors are therefore sent
into the target L-group, and the inverse proves equality. The twisted
space is also the right translate of this L-group by the datum parameter,
since the parameter differs from the twist by a dual Levi element. The
central factor in the parameter condition leaves this translate unchanged.

Continuous conjugation takes elements of the endoscopic dual commuting
with the entire endoscopic subgroup to elements with the same property
on the target side. It fixes the identity, so carries the identity
component into the target component. Transport of the Levi centers now
pulls back ellipticity, and inversion gives the converse.

A self-equivalence lying in the dual Levi is exactly an automorphism of
the datum there. All pair automorphisms normalize the twisted space by
the transport just proved. Twist stability puts the dual Levi in this
normalizer. To see normality, fix a point \(g\) of the twisted space.
Then \(yg\) belongs to the space exactly when \(y\) belongs to the Levi
L-group. Apply this test before and after conjugation by a space
stabilizer and restrict to elements of trivial Weil projection. Finally,
the kernel of the quotient map restricted to pair automorphisms consists
of elements in the dual Levi, giving the asserted datum automorphism
subgroup by the intersection calculation.
