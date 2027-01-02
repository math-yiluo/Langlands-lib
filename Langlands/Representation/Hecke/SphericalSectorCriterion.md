# Translation operators from the alcove relations

`Sector.data` constructs `TranslationData` from an orthogonal family of
normalized alcove operators satisfying `Rules` with nonnegative real
parameter $c$. The remaining hypothesis says that $N_s-c$ acts by a positive
scalar on the averaging idempotent of the compact open subgroup whenever
$s$ is simple and fixes the special point.

Take $T=N_t$ and $B_i=N_{b_i}$ in the notation of `SphericalShifts`.
Products of dominant translations lift to products of operators by length
additivity. This proves commutation, identifies powers of $T$ with operators
at distinct translations and yields the list identity: for a list of length
$m$, the sum of the displacements of the $b_i$ plus the sum of the listed
simple coroots equals $m v$. For the chosen list the coroot sum is $v$, so
$(\prod B_i)T=T^m$. Finally `Rules.wall` applies by the group identities
and the length and overlap calculations of `SphericalCrossings`. Its inverse
simple operator is precisely $N_{s_i}-c$, with the required scalar action.
