# The outside level test for unipotent classes

Arthur, *A stable trace formula I. General expansions*, §2, pp. 28–30,
restricts the sum in (2.6) by the outside levels. The restriction tests
the full rational element. `UnipotentOutsideStatement` gives a sufficient
condition for a representative of a unipotent orbital label to pass this
test. The criterion is derived from the following facts about powers.

* Over a characteristic zero field, positive powers preserve unipotence.
  Two unipotent elements have conjugate $n$th powers for a positive $n$
  if and only if they are conjugate. In a faithful matrix representation
  the unipotent $n$th root is a polynomial on unipotent matrices.
* Over a finite completion of a number field, assume a finite set meets
  every unipotent conjugacy class of the component. For every unipotent
  $x$ and every open subgroup $K$ there is a positive integer $n$ such
  that $x^n\in K$ and $x^n$ is conjugate to $x$. Compact containment
  provides a power in $K$, and finiteness allows iteration of that
  power until its class returns to the class of $x$.

For the global assertion let $a$ be a rational representative at $S$
with unipotent label and Jordan decomposition $x=su$. Assume the levels
are hyperspecial outside $S$. Fix an auxiliary finite set $V$ with
`GlobalKGroup.UnipotentRepresentatives` and suppose that $x_v\in K_v$
outside $S\cup V$. On $V\setminus S$ assume $K_v$ is open and the
localization of $u=s^{-1}x$ is unipotent. Then `a.pair.Meets S K`
holds, meaning that there is a single adelic conjugator taking $x$ into
the prescribed levels at every place outside $S$.

The local assertion applies to $u$ at the exceptional places because
$S$ contains all infinite places. The central unit $s$ preserves the
level condition. The assumption away from $S\cup V$ allows the local
conjugators to be chosen with finite support. Pointwise hyperspeciality
alone supplies no such compatibility between the levels at different
places.
