# The identity fibre and change of central character

Arthur, *A stable trace formula II. Global descent formulas*, §2, pp. 27–28, obtains (2.14) by comparing the central terms in the expansions of (2.7). This module derives the coefficient comparison for a label in the specified plain expansion of the identity fibre. Here “plain” denotes the trivial central datum on the same group. The result is conditional on period extraction and the identification of the plain group at the identity.

## The projected point

For a stable unipotent label, every class in its semisimple part is an identity class. Applying this to the class of the chosen lift shows that its representative belongs to the image of the central torus, the kernel of the local projection. `StableBase.projects_one` uses the compatibility of the two component indices to obtain the actual equality $x=1$ in the quotient. The rational identity is bounded outside the place set, central, semisimple in every representation and matches locally by ordinary conjugacy. This constructs `StableBase.unipotentOrigin`.

## Extracting the coefficient

`StableSum.PlainOrbits.atOne` uses this lift to select a global class. Its indicator is one. The whole fibre is a subsingleton and the quotient Tamagawa ratio is one. The component group is trivial, so the normalized sum becomes the finite sum on `atOne`. These plain indices inject into the singleton global orbit of unipotent indices with character. Thus there is at most one contributing index, with the empty set still allowed.

`CharacterReduction.Partition.unipotent_sum` applies the stable period comparison with the stated proper induction, invariant period identities, admissible projected test and its translates, partition with cancellation, simply connected derived group and nonzero evaluation. `unipotent_support` shows that a nonzero coefficient with character requires a plain index in the expansion. For such an index, `unipotent_compare` uses elliptic transport preserving the identity part to read the index in the ambient plain basis. It uses the invariant form equality for this transport and the resolved system at both endpoints. Unipotent support gives admissibility and elliptic comparison then gives (2.14) for this pair. The results leave open the construction of these partitions and the identification of the contributing indices with the full derived subset of §1.
