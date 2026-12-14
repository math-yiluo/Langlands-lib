# Reflection and the two-block coordinates

`blockReflection` applies the long Weyl conjugate of inverse transpose and changes the total rank from $m+n$ to $n+m$. This gives the two-block geometry of the reversal used in Shahidi's comparison. Its entry formula takes the inverse entry at the two interchanged, reversed indices. Applying the formula twice gives the identity.

Splitting the row and column indices at the two block boundaries shows that reflection takes the all-positive block Weyl representative to the reversed representative. It interchanges the diagonal blocks and applies `quotientReflection` to each. On the upper radical it gives `radicalReflection`, the negative transpose with both index orders reversed. Compatibility with the total-rank cast gives the same formula on the intertwining radical.

`leviUnipotentReflection` interchanges and reflects the upper unipotent groups. The identity `radicalReflection_leviSmul` follows by applying the ambient reflection to the block diagonal conjugation formula for the upper radical, then using injectivity of its coordinates. This accounts for the group action in Levi stabilization.
