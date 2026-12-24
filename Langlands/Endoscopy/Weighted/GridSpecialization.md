# Uniform specialization on finite grids

Let $R$ be a commutative ring and let $Y$ and $Z$ be two finite lists of
indeterminates. Fix a finite set of equations $g$ and a polynomial $f$
in $R[Y][Z]$. The condition `GridSpecialization.Excludes` at an evaluation
of $R[Y]$ into a field means that every tuple $Z$ satisfying all the
equations $g=0$ also satisfies $f=0$ in that field.

`GridSpecialization.specialize` supplies a bound $q$ depending only on
this system over $R$. Take any surjection $\varphi:R\to K$ to a field
and any finite set $T\subset K$ of cardinality greater than $q$. Assume
the exclusion holds after applying $\varphi$ and evaluating $Y$ at any
algebraically independent tuple over $K$ in any field extension in the
universe of the polynomial ring $R[Y][Z]$. Then there is a tuple in
$T^Y$ at which the exclusion holds in every field extension of $K$ in
the chosen target universe. The proof permits the two universes to be
different. This allows generic avoidance of bad intersections to be
specialized using coefficients in a finite subfield.

## Proof

`kernelPoint` is the prime ideal given by the kernel of a homomorphism
to a domain. The bad locus in $\operatorname{Spec} R[Y]$ is the image
of $V(g)\setminus V(f)$ from $\operatorname{Spec} R[Y][Z]$. By Chevalley's
theorem it is constructible, since adjoining finitely many polynomial
variables gives a finitely presented ring map.

The generic point for the coefficient specialization is the kernel of
$R[Y]\to K[Y]$. If it lay in the bad locus, take a prime above it in
$V(g)\setminus V(f)$ and pass to its residue field. The map on $R[Y]$
has the stated kernel and thus induces an injection on $K[Y]$ by
surjectivity of the coefficient map. The images of the parameters are
algebraically independent. The images of the auxiliary variables then
contradict the assumed exclusion. Conversely, a counterexample to the
exclusion in any field extension gives a prime over the corresponding
parameter point by taking an evaluation kernel.

The grid argument `constructible` applies to any constructible set,
here the complement of the bad locus. Write it as a finite union of
basic pieces $V(g_1,\ldots,g_m)\setminus V(h)$ and bound the total
degrees of the finitely many $h$. On a piece containing the generic
point, every $g_i$ maps to the zero polynomial over $K$ while $h$ maps
to a nonzero polynomial. Its degree in each parameter is less than
$|T|$, so it cannot vanish everywhere on the grid. A tuple where it is
nonzero belongs to that same piece.
