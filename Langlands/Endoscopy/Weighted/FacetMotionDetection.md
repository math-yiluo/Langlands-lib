# Detecting simultaneous transport with finitely many torsion values

`OriginMatrices.motionMatrix` removes the conjugation of the chart and uses
the pinned Chevalley representation. It is faithful by the monomorphism into
the general linear group. Write $\chi_i$ for its torus weights. Conjugating
the value of $p$ at $u$ to the value of $q$ at $u$ is equivalent to
$$
 u^{p(\chi_j)}=u^{q(\chi_i)}
 \qquad\text{whenever the matrix entry }g_{ij}\ne 0.
$$
This follows by multiplying a matrix on either side by a diagonal matrix.

For each entry where some pair in the given family has unequal exponents,
choose one such pair. There are only finitely many entries. If $m$ bounds
the absolute values of the chosen differences, set $n=mp_0+1$, where $p_0$
is the residue characteristic. Thus $n>m$ and $n$ is a unit. The separable
closure contains a primitive $n$-th root of unity. It lies in the valuation
ring by the valuation ring dichotomy and its power equation, which also
shows it is a unit there.

`OriginMatrices.exists_motionTests` tests only the chosen pairs at this one
root. If a forbidden entry were nonzero, $n$ would divide a nonzero difference
of absolute value less than $n$. Each remaining entry has equal exponents for
every pair, so the original transport equations hold at every parameter.
The argument also covers an empty set of forbidden entries.
