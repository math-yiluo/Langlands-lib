# Proper partitions on the translated component sum

This module applies `ComponentAverages` and `EllipticOrbits.regroup` to the coset required by `ProjectedComparison` when an even orthogonal parameter has an odd-degree block. The sign change uses `LateSplitSignStatement` as an input.

For a vector $t$ of bits, `partDegree` sums the degrees of the blocks on one side of its partition. The two sums add to the ambient degree, and the sum for bit one has parity equal to the determinant of $t$. Let $H$ be the connected subgroup of the full quotient and let $a$ be the generator of an odd-degree block. By `odd_outside`, $a$ lies outside $H$. If $t$ represents $a+y$ with $y\in H$, determinant zero would imply $a+y\in H$, contradicting this by subtraction. The degree on side one is therefore odd. The total degree is even, so the other degree is also odd. Both sides are positive and strictly smaller than the total. This is `translated_degrees`.

`TranslatedLifts` takes an elliptic orbit system indexed by copies of $H$ together with representatives in the translated coset. The number of copies is the global orbit count. `proper` applies the two degree bounds to every lift. For `regroup`, write $F$ for a function on the full quotient, $z$ for the Arthur class, $d$ for the orbit count and $y$ for the connected class of a lift. Use the split sign identity on the full quotient to replace the partition sign by $\epsilon(z+a+y)$. In Lean the `.unitary` index of that identity gives the subgroup `⊤` for any family of blocks. This is a specialization of a finite sign identity and has no implication for the kind of the original group. The orbit weights and inverse orders now sum to

$$
\frac{d}{|H|}\sum_{y\in H}\epsilon(z+a+y)F(a+y).
$$

The arithmetic properness statement uses the odd block and degree assumptions. The regrouping identity holds for any supplied translated lift system and the indicated sign hypotheses. The construction of such a lift system for matching global tests is separate.
