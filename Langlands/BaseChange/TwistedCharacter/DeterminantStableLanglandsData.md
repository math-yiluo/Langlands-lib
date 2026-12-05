# Langlands data stable under a unitary determinant twist

Let \(E\) be a \(p\)-adic field with topological data `T`. Write \(\chi_m=\chi\circ\det\)
on \(GL_m(E)\) for a smooth unitary character \(\chi\) of \(E^\times\).
`determinantTwistLanglandsDatum` twists each tempered block of a datum by \(\chi_m\).
The new blocks are irreducible by the twist equivalence and tempered by
`isTemperedModCenter_unitaryTwist`. The block shape and the strictly decreasing real
exponents are unchanged by this construction.

`determinantTwistStandardModuleEquiv` identifies the resulting standard module with the
\(\chi_n\)-twist of the original standard module. The determinant twist commutes with
the real determinant powers. On the parabolic, the character is the product of the
determinant characters of the blocks by `determinant_parabolic`. The proof uses the
normalized-product character-twist isomorphism and the block equivalences that commute
the two characters.

If \(\chi_n\otimes\pi\simeq\pi\) for an irreducible admissible \(\pi\) in positive rank,
`exists_determinantStable_temperedLanglandsHead` chooses an ordered tempered datum with
head \(\pi\). Twisting the datum gives another presentation of the same head.
`glRegularLanglandsDataUniqueness` supplies block isomorphisms after identification of the
shapes. The order-preserving self-equivalence of the block index is the identity.

`determinantStableLanglandsTraceSpan` works with a subspace of distributions for a
left-invariant Borel measure finite on compact sets. For each tempered datum with stable
blocks it takes a choice of standard-module twisting isomorphism whose trace is in the
subspace. Induction with the ordinary multisegment order puts the twisted traces of the
irreducible subquotients of the head kernel in that subspace.
`twistedDistribution_mem_of_irreducibleHead_characterTwist` then gives membership for any
twisting isomorphism of the irreducible head.

The classification and trace steps specialize the arguments in
`TwistedCharacter.StableLanglandsData` and `TwistedCharacter.StandardTraceSpan` to a
unitary determinant twist. Henniart–Lemaire (2011), II.5.9–II.5.10, gives the
corresponding standard-module argument for a field automorphism.
