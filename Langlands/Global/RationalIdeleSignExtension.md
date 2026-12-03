# Extending characters of the square-one rational ideles

A continuous complex character of the square-one ideles of \(\mathbb Q\) that is trivial on the principal signs extends to an actual Hecke character \(\chi\) of \(\mathbb Q\). If the original character has value \((-1)^e\) at the idele with infinite component \(-1\) and all finite components one, take \(e\) equal to zero or one. The extension has \(\chi_\infty(t)=t^e\) and \(|\chi(x)|=|x|_{\mathbb A}^e\).

For the finite construction, all square-one ideles are integral units. By continuity, a sufficiently small compact open subgroup of the integral units meets the square-one subgroup in the given character's kernel. Enlarge that open subgroup by the positive principal diagonals. A positive rational diagonal that belongs to the integral units is one by the product formula. Thus the enlarged subgroup still meets the finite signs in the character's kernel. Every finite idele is a positive principal diagonal times an integral unit by `RationalLattice.exists_pos_rat_mul_unit`. The quotient by the enlarged subgroup is therefore discrete and compact, hence finite. The sign character descends to its image in this quotient and extends to the whole quotient by `exists_complex_character_extension`. The resulting finite idele character \(\phi\) has finite order and is trivial on positive principal diagonals.

The definition `scalarIdeleCharacter` combines \(\phi\) with the real and finite valuations as

\[
 x \longmapsto x_\infty^e\, |x_f|_f^e\,\phi(x_f).
\]

The square-one subgroup has trivial finite norm, so this product recovers the original character there. The product formula makes it trivial on positive rational diagonals, and compatibility on the principal sign \(-1\) gives triviality on all rational diagonals. It thus descends to the idele-class group. The stated norm follows from the finite order of \(\phi\) and the product description of the idelic norm.

The extension implements the choice of scalar character preceding Lemma 5.6 and its modification in §5.3 of Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), printed pp. 137 and 143–144. The input is a character of the square-one subgroup and its compatibility on rational signs.
