# The residue plane for joining two intervals

`intervalArray` adds a free complex centre to the descending exponents of
an interval. For two intervals with lengths `m` and `n`, the residue plane
`IntervalJoinPlane m n` requires their centre difference to be `(m+n)/2`.
When both lengths are positive, this is equivalent to the last coordinate
of the first interval exceeding the first coordinate of the second by one.

The equivalence `intervalJoinEquiv` parametrizes the residue plane by the
centre `c` of the joined interval. The two original centres are
`c + n/2` and `c - m/2`. Their length-weighted mean is `c`. Under these
substitutions, concatenating the two arrays gives the array of length
`m+n` with centre `c`. The weighted-centre identity shows that if the
block rank `d` is common to the two intervals then the contribution to
the rank-weighted central equation is preserved.

This is the coordinate calculation in the change from `V(p) ∩ H` to the
merged interval plane in Mœglin–Waldspurger. Their contour move joins a
singleton to a later interval after permuting the intervals. The identity
holds for general interval lengths in the order of the joined positions.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section II.2, pp. 645–646 (PDF pp. 42–43), and §III.6, pp. 660–661
(PDF pp. 57–58).
