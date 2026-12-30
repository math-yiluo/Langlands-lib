# Comparing the ordinary orbital measures in a common chart

`OrdinaryVolumeStatement` is a local measure calculation for the ordinary side
of the [regular ray comparison](PrincipalRay.md). It fixes a Lie orbit term
$A$ with quotient measure and a group element $y$ such that
$p^{-1}yp=e(t^2 A.x)$ in a [conjugacy chart](OrdinaryRows.md). The group
orbital integral uses its own quotient measure $q$. Both quotient measures
use the same ambient Haar measure $\mu$ on a locally compact second countable
topological group $H$ with its Borel structure.

Here $X$ is a module over a nonarchimedean local field $F$ with a Hausdorff
topology and a continuous $H$-action commuting with scalars. Take
$t\in F^\times$ with $t^2 A.x$ in the source of $e$, and any $d\in\mathbb N$.
The coordinates are given by a map $C:V\to X$, where $V$ is locally compact,
totally disconnected and Hausdorff with a distinguished zero and a measurable
structure. The reference measure $db$ is positive on nonempty open sets and
finite on compact sets.

Assume the Lie stabilizer has [frame mass](../Tempered/FrameMassStatement.md) $a$
in coordinates $e\circ C$ relative to $db$. `OrdinaryCentralizerMass` says
that the centralizer measure $M$ of $y$ has mass $b$ in those coordinates
after conjugation by $p$. For every compact open $S$ in some neighborhood
of zero the $M$-volume of the elements $u$ with
$p^{-1}up\in (e\circ C)(S)$ must equal $b\,db(S)$, using real volumes
cast into $\mathbb C$. The pair $M,q$ must be normalized for $\mu$.
The two mass neighborhoods contain a common compact open neighborhood of
zero. Its $db$-volume is positive and finite, so one can cancel that volume
even if $a$ and $b$ vanish.

The conclusion supplies a group class $c$ for $A$ at the specified chart
point, with the weight prescribed by `InChartAt` at degree $d$ and scale $t$.
For every Schwartz–Bruhat test $f$, the **unweighted** integrals satisfy
$$a\,c.\mathrm{integral}(f)=b\,O_y(f;q).$$
The factors appear in this order because quotient measures scale inversely
with their stabilizer measures. This formulation allows zero coefficients.
It requires local mass identities as inputs and makes no assertion that a
specific choice of transfer factors satisfies them.
