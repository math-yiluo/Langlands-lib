# Lemma 61: the maximal order does not increase under a blow-up of maximal order

Module `Hironaka.Scheme.IdealSheaf.Order.Lemma61`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of dimension n over a characteristic-zero field. Let Z be smooth of dimension n−r with 1 ≤ r ≤ n and let η be the generic point of its support. Suppose both the order of I at η and the maximum order of I on X are m. Then `ord_controlledTransform_le` bounds the order of the controlled transform of mark m by m at every point of the blow-up. This gives the maximum order bound `maxOrd_controlledTransform_le`, and `maxOrd_weakTransform_le` uses equality of the two transforms at this mark.

Off the exceptional divisor (`ord_controlledTransform_le_of_notMem`), the controlled transform contains the total transform, and the projection is an isomorphism over the complement of Z, so its order at q is at most the order of I at the image of q, hence at most m. Over Z, specialization and the maximum hypothesis give order exactly m at the image point. Choose a stalk element of I of order exactly m; it belongs to the m-th power of the center ideal. The stalk of the blow-up at q is the localization of a chart ring of the local ring below at a prime of the fibre, and there the total transform factors as the m-th exceptional power times the controlled transform. The chart lemmas identify the quotient of the chosen element by that power with an element of the controlled transform, by canceling the nonzero exceptional parameter in the localized chart. The local order estimate for this quotient bounds the order of the entire transform. This is [Kol07, Lemma 61].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Lemma61.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
