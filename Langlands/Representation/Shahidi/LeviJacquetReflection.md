# Reflection of Levi-stabilized Jacquet integrals

`radicalReflectionMeasurable` is the negative transpose with both indices reversed, viewed as a measurable equivalence between the two rectangular spaces. Its measure preservation follows by testing on measurable rectangles. Each entry is negated, which preserves additive Haar measure, and the two finite products are interchanged and reindexed. The argument works for every scalar Haar normalization.

The transport argument of `HasActionStableIntegral.comp_equiv` extends to different source and target spaces. Pull back the compact open subgroup of the acting group and the compact open additive subgroup by the respective isomorphisms. Equivariance ensures that the image of every admissible truncation is admissible. Transport of the restricted measure preserves both integrability and the value. For the radical the required equivariance is `radicalReflection_leviSmul`.

The two final lemmas transport the original and swapped integrals whenever the scalar section evaluations agree under `blockReflection`. The Weyl element and radical formulas identify the section arguments. Negative transposition takes the last-row, first-column entry to its negative after reversing both orders, so the character scaled by $-1$ gives the original kernel.
