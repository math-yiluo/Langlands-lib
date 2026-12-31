# All simple scale profiles of a nonstandard triple

`NonstandardProfilesStatement` derives the numerical patterns used for
$N$ in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, p. 376, and vol. 2, VI.5.8, pp. 703–704. The patterns are
those of `Bound.Profile`. They refer to the scales on the simple roots of
the second group, or equivalently to the factors in the pushforward of
the corresponding simple coroots of the first group.

Take any nonstandard triple on two pinned groups over a field. In every
connected component of the second simple diagram, let $n$ be its number
of vertices. The scales are either constant or take two values $a,ra$
with $a>0$ and $r>1$. The following list is exhaustive. The last column
is `Kind.cost` before multiplication by the number of Galois translates.

| Profile | Size | Ratio $r$ | Vertices with larger scale | Cost |
| --- | --- | --- | --- | --- |
| identity | any | constant scale | 0 | 0 |
| BC | $n\ge2$ | 2 | 1 | $(n+1)(2n+1)$ |
| CB | $n\ge2$ | 2 | $n-1$ | $4n^2-1$ |
| F4 | 4 | 2 | 2 | 78 |
| G2 | 2 | 3 | 1 | 28 |

One can choose such a profile $k(i)$ for the component of each vertex
$i$. This gives `Describes T k degree` and the formula

$$
  \operatorname{inductionBound}(T)=
  \max_i \operatorname{degree}(i)\,\operatorname{cost}(k(i)).
$$

The degree counts the distinct Galois translates of the component. The
empty maximum is zero. Repetition of components in the maximum causes no
problem. Both names in rank two at ratio two give cost 15. The result
concerns the scale patterns and the corresponding integer. It makes no
assertion of a factorization of group schemes or of a chosen isomorphism
between groups in the constant case.
