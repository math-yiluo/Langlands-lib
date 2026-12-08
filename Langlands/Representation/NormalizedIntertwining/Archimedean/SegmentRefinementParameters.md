# The real-part bounds on refined segment parameters

A label `(i,l,c)` has parameter `k_i/2 - c + s_i + v_{i,l}`. In grouped order this
is the parameter in copy `c` of the refined segment with centre `s_i + v_{i,l}`.
The formula for `groupedStart` accounts for the centred convention of the discrete-series
diagram.

For entries from different coarse positions, an ordered gap greater than `−ε` stays
greater than `−1` after refinement, since the total absolute shift is at most `1−ε`.
Within a coarse position the two shifts differ by strictly less than `1`, which gives
the same bound. These computations apply to condition (a) on the copy order and
condition (c) on the grouped centres. For two copies of the same segment, the
integer spacing of the exponents and the strict shift bounds give a positive gap
from the earlier copy to the later one.

The formula and inequalities implement the refinement in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, §I.10 and §I.11, printed pp. 639–642.
