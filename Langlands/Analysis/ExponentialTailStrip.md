# Moving a cutoff on exponential tails

Let $w(a,i)$ be vectors in a complex inner product space with cutoff
parameter $a\ge 0$. `HasExponentialTails` assumes positive rates $r_i$ and
boundary vectors $b_i$ in a second complex inner product space, with
\[
 \langle w(a,i),w(c,j)\rangle
 =\int_{\max(a,c)}^\infty e^{-(r_i+r_j)t}\langle b_i,b_j\rangle\,dt.
\]
This identity is suggested by the overlaps of exponential profiles supported
on half-lines. It is the input for the following estimates, which do not
require an identification of the whole ambient space with a function space.

`cauchyTail` integrates at $a=c=0$ to give the Cauchy factor
$1/(r_i+r_j)$. For a finite family put $W(a)x=\sum_i x_i w(a,i)$.
`strip_norm_sq` proves
\[
 \|W(0)x-W(a)x\|^2
   =\int_0^a \left\|\sum_i x_i e^{-r_i t} b_i\right\|^2 dt.
\]
The proof subtracts the two half-line integrals for each pair of indices,
then sums the scalar identities using sesquilinearity. When $\sum_i x_i b_i=0$,
the exponential can be replaced by $e^{-r_i t}-1$ inside the sum. Its
absolute value is at most $r_i t$ for $t\ge0$, giving the estimate
\[
 \|W(0)x-W(a)x\|^2\le a^3\left(\sum_i r_i\|x_i b_i\|\right)^2.
\]
`strip_bound` expresses the estimate with an existential nonnegative constant.

Suppose the original tails are orthogonal to a subspace $S$ and, for all
sufficiently small $t$, the tails with cutoff $A|t|$ are orthogonal to both
$S$ and $T(t)S$, where $A\ge0$. `negligibleBoundary` uses $W(A|t|)x$ as an
approximant for every zero-boundary combination. The cubic estimate gives
norm error $o(|t|)$, as required in `TruncationDisplacement`. The constant
in the cubic estimate can depend on the combination because this last
conclusion is a limit for each fixed vector.
