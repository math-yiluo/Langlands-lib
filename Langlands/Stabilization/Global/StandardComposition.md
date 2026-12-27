# Standard characters from ordinary composition flags

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 155,
expresses irreducible characters in the standard characters and then uses
(3.5.5)–(3.5.6), pp. 155–156, to pass to lifted traces. The elementary
step here goes in the opposite direction of the first change of basis.
It supplies the composition formula used for [standard trace
interpolation](StandardTraceInterpolation.md) before triangular inversion.

Fix the ordinary test space $U$ with its Haar measure and a common test
ideal $D$. Let $P$ be the standard action indexed by a label $r$ in an
[ordinary inducing block](StandardFourier.md) $B$. For actions $\pi_j$
choose simple test cores $C_j$. A `TestFlag` starts at zero and extends a
subspace $W$ to an invariant algebraic subspace $V$ by an exact sequence

$$0\longrightarrow W\longrightarrow V\xrightarrow{q} C_j\longrightarrow 0.$$

Here $q$ carries $P(f)$ on $V$ to the action of $D.\mathrm{incl}(f)$ on
$C_j$ for every $f\in U$. Each step adds one to the multiplicity at $j$,
so a finite flag yields a finitely supported function $m$.

`StandardCompositionStatement` assumes such a flag and that every $P(f)$
has finite rank and image in its final subspace. It concludes

$$ B.\mathrm{standard}(r,f)=\operatorname{tr}P(f)
   =\sum_{j\in\operatorname{supp}m}m(j)\operatorname{tr}\pi_j(f). $$

All operators use the given Haar measure. There is no averaging factor.
The filtration, finite rank, and realization of the simple cores are
hypotheses. Identification of a distinguished quotient and weight bounds
on the remaining constituents are separate from trace additivity.
