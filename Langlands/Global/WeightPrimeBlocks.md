# Prime blocks of a family of number fields

Let $(E_i)_i$ be a finite family of number fields over $F$. For a finite
place $v$ of $F$, `weightPrimes E v i` is the image of the finite type
`AdelicFunctoriality.FinitePlacesAbove (E i) v` in the primes of $E_i$.
The corresponding `PrimeBlock` tags each prime by its field index.

`WeightPrimeBlocksStatement` asserts the membership criterion by lying over,
disjointness in each field for different $v$, and the bound
$\sum_i [E_i:F]$ on the block size. For $r=(Nv)^{-1}$, a coordinate $a$
corresponding to a prime of relative residue degree $f_a$ has weight
$q_a=r^{f_a}$. If $H$ is nonnegative on the valuation vectors and
$H(\mathbf 1_a)\geq 1-r$ for every $a$ of relative residue degree one, then
for every coordinate

$$q_a\leq r,\qquad q_a(1-H(\mathbf 1_a))\leq r^2.$$

This is the first-order bound in `ShellDeviationStatement` for these blocks.
The size and weight formulas come from the degree identity for ramification
and inertia and the norm formula for primes. The separate condition on
residue degree one arises because all larger degrees already give a factor
at most $r^2$ in the shell weight $q_a$.
