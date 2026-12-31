# Fixed columns and the precedence order

Two singleton segments from columns fixed by a pairing under the pinned automorphism cannot satisfy Zelevinsky's precedence relation. This is an internal observation for rearranging the central columns in the geometric comparison of AGIKMS §4.3.

`power_glTwist` gives the real determinant character under pullback. As in the calculation for complex powers in [PinnedPullbackProof](../TwistedGL/PinnedPullbackProof.md), the continuous field involution preserves the residue-normalized absolute value, conjugation cancels from the determinant and inverse transpose inverts the norm.

In `fixed_twist_zero`, let $A$ and $B$ represent the two fixed cuspidal data, with $B$ equivalent to $A$ twisted by the real power $t$. Composing this equivalence with the fixedness equivalences and pulling it back gives an equivalence of the twists of $A$ by $t$ and by $-t$. Twisting both by $-t$ shows that $-2t$ stabilizes $A$. Freeness of real twists for irreducible admissible representations of positive rank forces $t=0$.

`PairedBy.fixed_not_precedes` applies this to the positive integral power in the definition of precedence. The proof also works when the two columns coincide.
