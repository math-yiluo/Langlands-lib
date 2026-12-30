# Local discreteness of walls and the action of an alcove fixer

These are consequences of the definitions in `FacetHeckeFormula` and
`FacetIwahoriHecke`. They give a rigidity argument for the full pointwise
fixer that uses the geometric Lie filtration and the character heights.

## Short segments

For a positive integer $e$, `Transport.rootLevelGrid` collects the root
levels with values in $e^{-1}\mathbb Z$, whether or not they occur as
walls. For a realization `hC` of a transport `t`, one such grid contains
all the walls (`Chart.Realizes.wall_grid`).
Indeed, a nonzero root coordinate at depth zero lifts by
`Chart.Realizes.leading_range` to a coordinate of a rational vector.
Its valuation equals the negative of the root value since the leading
coefficient is nonzero. The uniform denominator in `denominatorStatement`
therefore works at every wall.

Along a line through a regular position $c$, each of the finitely many
root values stays strictly between the previous and the next grid levels
for sufficiently small parameters. The only possible grid value in this
interval is the original value. Thus a wall meeting such a short segment
would contain $c$, contradicting regularity. `Chart.Realizes.small_segment`
takes a positive rational parameter at most one in this interval. The
position equations are affine and hold on the whole line.

## Rigidity

`Chart.mem_alcoveFixer_iff` writes membership as the family of fixation
conditions at positions in the alcove. In particular this includes $c$
by `Transport.Regular.sameAlcove`. The lemma `Chart.splitBound_step` uses
convexity of the inequalities defining the split bounds in the pair
(position, depth) for a fixed Lie vector.

Suppose $g$ fixes the alcove of $c$ pointwise and carries $v$ to $w$.
For a root $a$, the adjoint translate of its chart vector has depth at
least $a(c)$ at $c$ and at least $a(v)$ at $w$. Interpolate at
$p=c+s(w-c)$ in the alcove with $0<s\leq 1$. At $p$ the same bound holds
for the original root vector, since $g$ fixes $p$. Therefore

$$a(c)+s(a(v)-a(c))\leq a(p)=a(c)+s(a(w)-a(c)).$$

This gives $a(v)\leq a(w)$, and using the inverse gives equality.
The geometric filtrations thus agree, and the character heights of $g$
vanish since it fixes $c$. Consequently the identity also carries $v$ to
$w$ (`Chart.Carries.one_of_mem_alcoveFixer`). This conclusion allows for
central directions invisible to both tests.
