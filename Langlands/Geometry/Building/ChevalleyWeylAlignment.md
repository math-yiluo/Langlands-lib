# Weyl alignment of simple-root bases

For two bases of a finite reduced root datum, minimize the number of positive roots of the first base sent to negative roots of the second. Right multiplication by a simple reflection would reduce this number if its simple root mapped to a negative root. Induction on positive roots then shows that the minimizing permutation identifies the positive systems, hence the simple supports. A Weyl permutation preserving the simple support has inversion count zero, so its reduced word is empty.

`pinnedWeylRepresentative` evaluates a reduced word in the pinning's
canonical simple-reflection lifts. The faithful absolute root permutation
action identifies the orders used by the Weyl permutation group and by the
actual Weyl quotient, so `titsBraid` supplies the braid relations used by
`braidSection`. The representative acts on the roots by the given
permutation. Each simple lift fixes the split Chevalley origin because its
normalized middle root point has value zero. Their product fixes the origin
as well.

If a coefficient transport preserves both bases and takes each simple lift
to the corresponding simple lift, the transported word has the same length
and sends the first simple support to the second. Uniqueness of the aligning
permutation gives the same Weyl element. The two words therefore give the
same rational normalizer point.

This is the pinned normalizer construction in Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Fact 2.9.13, printed p. 116 (PDF p. 147), together with the split apartment
reflection at the unit root point. The proof uses the braid relations already
proved in `TitsBraidProof` and the reduced-word comparison in `WeylPerm`.
