# Changing two test factors separately

`HasKPCrossComparison` abstracts a consequence of `HasOrbitalProducts`.
In that setting, taking a prescribed elliptic power test at either one of
two distinct places suffices for the product identity. Consequently the
same coefficients work for tuples retaining both tests and for tuples
retaining just one of them.

In the abstract formulation, $u_v$ is the source value and $t_{v,i}$ the
value at index $i$. The test predicate is $R_v$, the index restriction is
$A$ and the common coefficients are $d_i$. Prescribe tests $g,f$ at $b,w$.
For every allowed tuple $x$ satisfying $x_b=g$ or $x_w=f$ the condition is

$$
\sum_{i:A(i)} d_i\prod_v t_{v,i}(x_v) = \prod_v u_v(x_v),
$$

with convergence over finite subsets, using zero terms outside $A$.
`normalize` divides by the right side when each source value is nonzero.

## Witness from three tuples

`witness` supposes that $g,f$ are allowed and have nonzero source values.
A match $M(v,i)$ implies equality of the two local functions. A list
predicate $L(v,i)$ is given at each place. Assume there is an allowed
selector with nonzero source value at each place annihilating the listed
mismatches there. The lists need only admit such selectors.

Start with selectors everywhere. Form three tuples, using both prescribed
tests, only $f$, and only $g$, respectively. Normalize all three sums to
one. The first minus the other two has real part $-1$, hence some term
has negative real part by `kpNegativeDifference`. This index satisfies $A$,
has nonzero coefficient and matches wherever listed away from $b,w$.
Otherwise all three contributions would vanish.

At least one of the following holds at this index.

* Both prescribed tests detect it and the match statuses at $b,w$ agree.
* The test $f$ detects it at $w$ and it is an unlisted mismatch at $b$.
* The test $g$ detects it at $b$ and it is an unlisted mismatch at $w$.

Indeed if the last two possibilities fail, replacing either prescribed
test by its selector preserves the normalized contribution on a match
and kills it on a mismatch. Thus a nonzero difference requires nonzero
original contribution and either two matches or two mismatches. No
positivity condition is imposed on the coefficients.
