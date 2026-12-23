# Pairings for a doubled character

`BinaryPairingStatement` treats a `GoodFamily` with two isomorphic
one-dimensional good occurrences. Write $F$ for this family, $U$ for the
open identity subgroup of $H$, and $\epsilon$ for a chosen complementary
involution as in `IndexTwo`. Fix a character $\chi$ of $U$ with open
kernel, invariant under conjugation by $\epsilon$.

The packet type is `PairedPacket` over admissible irreducible classes of
$H$ and the full component quotient of $F$. `BinaryPairing.OnWeight`
requires distinct labels, a bijection to the characters of the quotient,
and a nonzero $\chi$-eigenvector in the restriction of each label's model.
The occurrences of the packet and the two occurrences of the block are
separate index types.

For either choice $\kappa=\pm1$, such a packet exists with the following
property `BinaryPairing.Signed`. For each block coordinate $c$, put

$$ s_j = \kappa\,\langle e_c,\pi_j\rangle . $$

The labels are extensions of $\chi$ to lines on which $\epsilon$ acts by
$s_j$. The corresponding inclusions and projections split the smooth
induction of $\chi$ with these same eigenvalues for left translation by
$\epsilon$. Conversely, any packet satisfying `OnWeight` has this property
for some common $\kappa$. If $\chi$ has unit modulus then **every model in
that packet is unitarizable**.

The component quotient and the use of full orthogonal group labels follow
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §§1.5–1.6, pp. 20–22, especially Remark 1.6.2. The binary setting
appears in Example 4.4.1, p. 89. This calculation derives the two possible
orientations algebraically. Identifying the one selected by endoscopic
transfer requires additional input. The theorem imposes no endoscopic
character relation on the packets it constructs.
