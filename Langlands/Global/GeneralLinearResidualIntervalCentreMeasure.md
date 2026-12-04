# The transverse coordinate and the measure for a join of intervals

For two intervals of lengths `m` and `n`, `intervalCentreChange` takes two
real centre coordinates to their length-weighted mean and their difference.
The difference is the coordinate transverse to the residue plane. The sum
of the old contributions to the central equation is the new common centre
multiplied by the combined length and the common block rank.

The matrix has determinant `-1`, so it preserves product Lebesgue measure.
This allows the pair of centre integrations to use the common centre and
the transverse coordinate with unit absolute Jacobian. The calculation
uses the two-coordinate product measure, before imposing the central
equation on the common centre and the remaining intervals.

This is the measure calculation behind the coordinate change for a join
in the residue recursion of Mœglin–Waldspurger. Their slice measures use
the original measure divided by the successive differences, and their
contour move uses a singleton with a later interval. The matrix calculation
applies to any two interval lengths with positive total length.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section II.2, pp. 645–646 (PDF pp. 42–43), and §III.6, pp. 660–661
(PDF pp. 57–58).
