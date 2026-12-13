# Simultaneous localization of virtual polarization changes

`VirtualDifferences.exists_localizes_of_unobstructed` proves the universal
localization clause of `CanCorrectVirtual`. Assume that the ambient algebra
is a division algebra and that the CM centre \(K\) contains the imaginary
quadratic field \(L\). For any rational similitude \(\gamma\), any prime
\(p\) and any family \(\beta\) with `β.Unobstructed L`, there is one
rational virtual change \(b\) with `β.Localizes b`. In particular the real
class of \(b\) is the class of one. No regularity assumption on \(\gamma\)
is needed for this implication.

## Proof

Write \(S=K[\gamma]\) and \(T\) for its fixed field. The operation
`VirtualChange.rationalStar` restricts the involution of \(S\) to rational
scalars. It fixes \(T\), and the quadratic degree of \(S/T\) follows from
`similitudeSubfieldFixed_finrank`. The involution acts nontrivially on
\(L\). Indeed, composing an embedding of \(K\) into \(\mathbb C\) with
the given inclusion of \(L\) identifies both CM conjugations with complex
conjugation. Trivial action on \(L\) would therefore contradict the
nontriviality of its CM conjugation.

Take the scalar witnesses to `Unobstructed`. Combine the changes and
scalars into two families on the places of \(\mathbb Q\), assigning the
change one at infinity. The image of the specified finite set away from
\(p\), the place of \(p\) and the unique infinite place are disjoint.
Outside their union both families are one. `evenAt_iff_norm` computes the
norm test for each adjusted unit of \(T\). Naturality of
`IsRationalTensorNorm` in both directions along the completion
isomorphisms identifies the tests at \(p\) and infinity with those over
\(\mathbb Q_p\) and \(\mathbb R\). Expanding the sum over the disjoint
union gives exactly the even sum in the hypothesis.

Apply `exists_prescribed_of_even` to the adjusted units. It gives
\(x\in T^\times\) and local units \(z\) in the scalar extension of \(S\)
with \(1\otimes (a_v b_v)=(1\otimes x)\sigma_v(z)z\). The inclusion of
\(S\) into the ambient algebra intertwines the extended involutions, as
checked on pure tensors and extended by addition. Its image after base
change commutes with \(1\otimes\gamma\) since \(S\) is commutative and
contains \(\gamma\). Multiplying by the inverse of the image of \(a_v\)
gives the witnesses required by `Equivalent`. Thus `ofFixedUnit hD x`
works at every place.

## Source

This is the fixed-field norm implementation of the global lifting step in
R. Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS
5 (1992), proof of Lemma 18.1, printed pp. 439–440, especially p. 440.
The argument here starts from the explicit product obstruction. The
construction of the local differences and the realization of the resulting
change are separate clauses of `CanCorrectVirtual`.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
