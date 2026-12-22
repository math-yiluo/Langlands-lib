# The trace sum at a test with outside units

`AdelicUnitSumStatement` gives the trace decomposition used on the
right of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, volume II, X.5.7 (1), p. 1215. It adapts the decomposition in
X.5.3, p. 1208, to a test with prescribed units outside a finite set.
The combination itself can have constituents ramified outside this set.

Given a semi-finite combination $a$ and an adelic test $f$, every
sufficiently large $V$ contains the ramified places of the data and
satisfies `IsUnitOff` for $f$. At any such $V$, a nonzero integrated
operator implies existence of an outside fixed vector. For each
infinitesimal character $\nu$ only finitely many of the trace values
$\operatorname{tr}\pi_\nu(c^V)(f)$ are nonzero, and their sum is the
trace at $\nu$. The series in $\nu$ of these inner sums converges
absolutely and has total $\operatorname{tr}\pi(f)$.

This is an ordered sum. No assertion of absolute summability over all
pairs or of a decomposition of formal coefficients ramified outside
$V$ is needed.
