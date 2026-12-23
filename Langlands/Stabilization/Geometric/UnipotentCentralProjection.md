# Central projection on the unipotent part

This is a single-level comparison for the ordinary expansion. Its source
is J. Arthur, *A stable trace formula I. General expansions*, §1, (1.4)
and §2, pp. 27–30, (2.4) and (2.6). Work with a global central extension,
a character of its kernel, levels hyperspecial outside $S$, and the
orbital labels of a distribution basis at $S$.

## Indices and multiplicities

Write $p=(i,x,s)$ for a rational representative in component $i$ with
semisimple part $s$. If its label is unipotent, $s$ comes from a rational
central unit. Consequently the local neutral centralizers map onto the
full local groups. The rational component stabilizer of the unipotent
coordinate in (2.4) and the central unit stabilizer of the simultaneous
class in (2.6) both have order one. For two such representatives,
`SameRationalClass` is equivalent to equality of the tagged local
conjugacy classes of $s^{-1}x$.

`UnipotentCentralProjectionStatement` asserts these facts and the
resulting size of the family in `InvariantExpansion` for a unipotent label
$e$. There is at most one representative. There is one exactly when some
rational representative of $e$ meets the outside levels up to conjugation.
This restriction concerns the whole element $x$. The indicator in (2.4)
tests $s$ only.

## Coefficients

Let $P$ be a finite family of unipotent lifts with raw coefficients $a_b$.
Assume the nonzero rows meet the outside levels and have distinct tagged
local unipotent classes. Every nonzero row $y$ of the ambient expansion at
$e$ must have a matching class in $P$. At every match,
`InvariantRow.FromUnipotent` requires a scale $z\in\mathbb C^\times$ with
$$
 I_y(f)=z I_b(f),\qquad
 a_y=i^G(S,s)\,|\operatorname{Stab}(s,u)|^{-1} a_b/z
$$
on the given test space. This is the comparison of individual integrals
and (2.4) in the chosen measures. The inverse scale compensates for the
change of integral.

Assuming (2.6) in the form `InvariantExpansion.Projects`, the conclusion
`P.ProjectsAt C a e` is
$$
 a^G_{\mathrm{ell}}(e)
 =\sum_{b:\,\mathrm{label}(P_b)=e} a_b\,r_b ,
$$
where $r_b$ is the orbital ratio in (1.4). The comparison uses the
nonvanishing of the common basis vector to convert the equality of
integrals to an equality of ratios. Existence of the expansions, the
raw coefficient formula and the integral comparisons are inputs.
