# Real bases on the joined chart

The construction implements the change of real base around formulas (4)–(6) of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, pp. 661–662. It concerns the planes and their labels. Equality of the two integrals under deformation needs regularity and bounds on the integrand.

`HasDatumLabels.exists_joinBase` starts with a singleton at `j`, a distinct interval `h` with the same label, and a Euclidean unit direction with common positive slope for the differences of `j` against all other intervals. Delete `j` in order, increase the length of the retained copy `i` of `h` by one, and inherit the labels. The new base `y` is obtained by projecting the retained heights to the new weighted hyperplane. `IsJoinBase` records the indexing, lengths and preserved differences.

The actual crossing plane is based at `raiseCentre y i (1/2)`. Indeed, all stationary differences are unchanged on the incoming line, and `intervalCentreJoinBase` increases the target height by half the singleton length. Equality of differences determines a weighted centre uniquely by `centre_ext`. The isometry `intervalCentreJoinIsometry` identifies the imaginary directions and the joined slots give the original spectral parameter at the pole.

When `j < h` the lengthened interval lies in the tail and an initial singleton prefix before `j` survives unchanged in length. Admissibility with prefix length `j.val` and separation modulo half-integers pass to `y` from the old base. Separation holds again at the crossing base. Along the closed half-step the prefix gaps decrease by at most a half and the tail diameter increases by at most a half. No separation in the interior of the segment is assumed.
