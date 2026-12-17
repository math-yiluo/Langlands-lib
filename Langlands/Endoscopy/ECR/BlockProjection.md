# Ordinary projections on a two-block Levi

This module constructs the two individual block tests used in the ordinary support calculation before Lemma C.3.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3). It derives a one-sided formula from the derivative and support calculation of `RightBlock`.

For $a,b>0$, pull back along product coordinates on the standard $(a,b)$ Levi. `leftProjection` uses the order $(a,b)$, while `rightProjection` uses `rightCoordinates` in order $(b,a)$. Apply `OrdinarySelection.project` to the first coordinate in each case. On ordered irreducible admissible factors $X,Y$, the right projection for $\tau$ gives $[X]$ if $Y\simeq\tau$, and zero otherwise. The left projection interchanges the roles. These formulas follow from `project_pair` by transporting the finite tensor to the binary tensor, including the tensor commutor in the right projection.

For a realization of a cuspidal datum $\rho$ on $\tau$, `CuspidalRealization.equiv_iff` identifies equivalence to $\tau$ with supercuspidal support $\{\rho\}$ for irreducible $Y$. In one direction the proof transports the singleton support of a representative. In the converse direction the singleton support makes $Y$ supercuspidal, so its own singleton support identifies its datum and uniqueness of realizations applies.

Consequently `rightProjection_rule` supplies the tensor rule of `RightBlock`. For irreducible admissible $\tau$ and the graded induction hypotheses, `supportDeletion_jacquet` identifies $\delta_\rho$ on degree $a+b$ with normalized Jacquet restriction followed by this right projection and inclusion into degree $a$. The result applies to every virtual finite-length class.
