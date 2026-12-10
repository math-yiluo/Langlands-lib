# Matching elliptic Cartan root characters

`cartanRootCharacterFamily` collects the root-character values of a Cartan
element in a single homomorphism. For an elliptic Cartan subgroup of an
inner-type real reductive group, `exists_cartanZeroExp_rootCharacter_eq`
shows that every element has the same image as an exponential from the zero
Cartan Lie algebra.

A regular Cartan direction selects the roots with positive imaginary value.
If two distinct simple roots had positive coroot pairing, their difference
would be a root. One sign of the difference would be positive and would
decompose one of the simple roots. Thus the simple coroots have pairwise
nonpositive negative trace pairing. They all lie in the same open half-space,
so positive definiteness on the compact Lie algebra gives their linear
independence. This uses the criterion of Serre, *Complex Semisimple Lie
Algebras*, Chapter V, §9, Lemma 4, as formalized in Mathlib.

The simple coroots form a basis of their span. Assigning the arguments of the
root-character values on that basis gives a linear functional. Extend it to
the compact part of the Cartan and use the nondegenerate negative trace form
to realize it by evaluation against a Cartan direction. Its exponential
matches the simple-root characters because those characters have modulus one.
Induction on the positive roots ordered by their value on the regular
direction extends the equality by multiplication, and inversion extends it to
the negative roots.
