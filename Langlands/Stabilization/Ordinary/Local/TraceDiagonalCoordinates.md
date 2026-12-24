# Ordinary and stable diagonal coordinates near a compact trace set

`TraceDiagonalCoordinatesStatement` concerns the orbital quotient $A$ for local test data at a finite place of a number field. Assume componentwise Levi inclusions in ambient groups, convergent coherent orbital measures and a choice of representatives for the stable rows. The parameter $p$ consists of traces of matrix representations trivial on the specified central image. Fix a compact set $C$ of parameters and assume that the local test quotient at $C$ is finite dimensional over $\mathbb C$.

Write $P$ for `regularNear A p C` restricted to indices whose images in the ambient groups are strongly regular. Let $L$ be `geometricAt` for the unrestricted filter and $B$ its intersection with the annihilator of the stable kernel. Take any Shalika representative $g$ at $C$.

The statement gives `RowDiagonalLaw` for each of two choices of $(r,V)$, ordinary orbital evaluations in $L$ after applying $g$, and stable rows in $B$ after applying $g$ near $C$. For a finite basis $b$ of $V$, write $k_j(i)$ for the $j$th coordinate of $g(r_i)$, extended by zero outside $V$. Every tuple $c$ has a test, chosen linearly in $c$, with basis evaluations $c_j$. More precisely, for any test class $f$,

$$
r_i(f)=\sum_j k_j(i)c_j \quad\text{eventually along }P
\quad\Longleftrightarrow\quad b_j(f)=c_j\text{ for all }j.
$$

Two such sums agree eventually exactly when their tuples agree.

There is also a compatibility for an arbitrary basis $a$ of $L$ and a finite basis $b$ of $B$. Denote the corresponding ordinary and stable coordinates by $k^a$ and $k^b$, and the stable coefficients by $s_{it}$. Eventually along $P$, simultaneously for every ordinary index $u$,

$$
\sum_{t\in\operatorname{supp}s_i}s_{it} k^a_u(t)
=\sum_d k^b_d(i)\,[b_d]^a_u.
$$

The matrix on the right represents $B\hookrightarrow L$. This derives a local unweighted form of the coefficient argument motivated by Arthur, *A stable trace formula III*, §3, pp. 33 and 37–38, following (3.4) and (3.7). It assumes finite dimensionality and a representative and makes no assertion about weighted expansions.
