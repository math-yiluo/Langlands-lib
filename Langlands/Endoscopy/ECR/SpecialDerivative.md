# Derivatives of a special quotient

For the ordinary support calculation in Appendix C.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, one needs to distinguish the two ends of a segment. This module computes the Bernstein–Zelevinsky derivative on the special quotient side of the segment correspondence. The calculation uses the two-block Jacquet formula of Zelevinsky (1980), Proposition 9.5, and the Jacquet description of derivatives in Proposition 3.7, through `segmentHeadJacquetFormula` and `nonempty_derivative_equiv_first`.

Write $S(\Delta)$ for the class of the special quotient, $r$ for the cuspidal rank, and $m$ for the length. Write $S_q$ for `specialTailClass`, the special quotient of the terminal segment after deleting the first $q$ cuspidal members. Take $S_m$ to be the rank-zero unit and $S_q=0$ for $q>m$. In the graded Grothendieck group `specialDerivative_multiple` and `gradedDerivative_special` give

$$
 S(\Delta)^{(qr)}=S_q,\qquad D S(\Delta)=\sum_{q=0}^m S_q.
$$

For $0<q<m$ the Jacquet module is the external tensor of the terminal and initial special quotients in that order. `segmentHeadTopDerivativeLineEquiv` gives a one-dimensional top derivative for the initial factor. The partial derivative therefore gives the terminal factor. The homogeneous inclusion removes the rank transport in this comparison. At full order the same line theorem gives the unit, and at order zero the derivative is the identity. Other positive orders below full rank vanish by `specialDerivative_of_not_dvd`, since their Jacquet modules vanish. For the total formula the proof restricts the finite sum to the image of the injection $q\mapsto qr$.
