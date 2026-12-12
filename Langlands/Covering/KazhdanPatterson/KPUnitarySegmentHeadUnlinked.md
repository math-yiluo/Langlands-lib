# Unitary central characters and weak linkage

`KPCuspidalSegment.not_isWeaklyLinked_of_unitaryHeads` is a combinatorial step in the irreducibility argument for Zou, *Local metaplectic correspondence and applications*, Proposition 3.17. It assumes uniqueness of the positive reducibility exponent and uses only unitarity on the centre of each segment head. Its conclusion also applies when the segments lie on cuspidal lines identified by a finite-order determinant twist.

## The zero twist

`unitaryCentralCharacterTwistZero` takes a unitary central character for a representation $ρ$ and a homomorphism to a general linear group over the local field. It equips the twist by the zeroth real power of the absolute determinant with the same unitary central character. The character, its open kernel and its unit norm are unchanged. The action formula follows by evaluating the zeroth power as one. This construction allows an untwisted representation to serve as the second twisted representation in the central norm comparison.

## Scalar norms

Take a segment with base of rank $r$, step $e$ and mean exponent $b$. By `exists_unitaryCentralCharacter_realPowerTwist`, a real determinant twist of the base by some $t$ makes its central character unitary. This uses the central character of an irreducible representation of the local cover and `exists_kpRealPowerCharacter_unitaryCentralCharacter`. Twisting the head by zero preserves its unitary central character. Hence `IsKPSegmentHead.unitary_twist_exponent_eq` gives $t=b$.

The lift of $a^n I_r$ is central. On the base its scalar has norm $|a|^{-rnt}$ by the twisted unitary character. At the integer coordinate $x$ on the cuspidal line the norm acquires a further factor $(|a|^{nr})^{ex}$ by `norm_memberScalarValue`. Combining these formulas gives

$$
  |a|^{nr(ex-b)}.
$$

This norm is a function of the weak class, so it is available even when matching the two lines only up to weak equivalence.

## Alignment

If two segments were weakly linked, `isWeaklyLinked_iff_exists_offset` would supply an integer shift $k$ matching the weak classes at $y$ and $y+k$ for all $y$. Choose $0<|a|<1$ and compare the exponents above at $y=0,1$. Subtraction equates the slopes $nre$. Since this common slope is positive, the intercepts give equal midpoints after the shift. Doubling the midpoints gives an integer identity. Of two integer intervals with the same midpoint one contains the other, contradicting the two noncontainment conditions for linkage.
