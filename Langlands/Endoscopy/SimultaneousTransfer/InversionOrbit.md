# Prescribing the integrals on the square classes

`Inversion.orbit` proves [OrbitStatement](Inversion.md). By `conj_eq`,
conjugation multiplies $p$ by an inverse square. Conversely, if $q=p y^2$,
then $y^{-1}$ conjugates $p$ to $q$. A stabilizer element has square one,
so the stabilizer consists of $1$ and $-1$, distinct in characteristic zero.
Left invariance of the chosen Haar measure and the right action law show
that conjugate points have the same normalized orbital form. In particular,
one can replace $p$ by `rep (cls p)`. To see that the square class group
is nontrivial, `FML.ord_surjective_nonzero` gives an element of normalized
valuation one. Every nonzero square has even valuation.

For each class $a$, the map $c(x)=\operatorname{rep}(a)/x^2$ is open by
openness of squaring and proper by `kpTrace_isProperMap_pow`. The units
are locally compact, totally disconnected and Hausdorff.
`HarmonicAnalysis.exists_compact_clopen` supplies a compact open set $U$
containing $c(1)$ and contained in the image of $c$. Its indicator is a
Schwartz–Bruhat test. At $a$ its orbital integral is $\sqrt{|2|_F}$ times
the mass of $c^{-1}(U)$, a nonempty compact open set. This mass is finite
and positive for any choice of Haar measure. The square root is positive
even in residue characteristic two, since $2\ne 0$ in $F$.
Every other class misses $U$, hence gives zero. Scaling each
indicator by the desired value divided by its nonzero integral and summing
over the finite class group produces the required test.
