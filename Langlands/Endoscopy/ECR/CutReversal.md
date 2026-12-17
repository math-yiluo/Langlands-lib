# Reversing the two Jacquet blocks in product coordinates

The ordinary support calculation for the twisted derivative of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.3, requires projections on both ends of an ordered Levi. This module derives the exchange of ends from `Aubert.jacquetCompatibility` for general linear groups.

Let $a,b>0$, let $x$ be an exact finite-length class in rank $a+b$, and let $A$ denote the unadjusted alternating operator, also on the Levi. Write $J$ for normalized Jacquet restriction. For a representation $\tau$ of the rank $a$ group, `projection_reversal` proves

$$
 P^{\rm right}_\tau J_{b,a}(Ax)=P^{\rm left}_\tau A_{a,b}(J_{a,b}x).
$$

Here `moveRank` transports a class across $a+b=b+a$ on the left. By equality elimination it preserves the graded inclusion and commutes with the alternating operator.

Jacquet compatibility expresses the left Jacquet class as the pullback of the Levi alternating sum along the reversal permutation. In the product coordinates of the right projection, the two factors occur in the order $a,b$. Composing that chart with the outer reversal thus gives precisely the inverse of the usual ordered Levi chart. The proof checks its values at both block indices after transporting the block shape, uses functoriality of pullback on the exact Grothendieck group, and applies the same ordinary selection map on both sides. The support sign used to adjust the alternating operator is a separate calculation.
