# The stable source and the passage to (3.7)

`StableGermDiagonalStatement` treats Arthur, *A stable trace formula
III*, §3, pp. 34–38, (3.5)–(3.7), in the case of the stable source.
It also gives a converse in the finite dimensional local setting.
The converse is a consequence of the support and expansion hypotheses
on the orbital quotients.

Work over a nonarchimedean local field of characteristic zero. Fix
stable inputs \(S\), system \(Z\), Levi and ambient centres \(D,U\),
and a finite family of intermediate terms. Assume the local induction
hypotheses for stability and stable germs on the indicated domains.
For \(E=S.\mathrm{integral}(Z)\), suppose that the expansion on the
stable equisingular filter at \(D\) has top \(g\), ordinary projection
\(p\) at \(D\) and the specified intermediate sum \(J\). Thus on
each test the lower terms are \(E\circ p+J\).

Write \(K\) for the kernel of all ambient stable rows on test classes.
The following conditions are equivalent.

1. Eventually on the stable equisingular filter the distribution
   \(g(\delta)\) belongs to the stable fibre over \(U.c\).
2. For each \(f\in K\), eventually on that filter,
   \[
        E(\delta)(f)=E(p\delta)(f).
   \]

The neighbourhood in the second condition may depend on \(f\).
Under the first condition the stable source fibre \(B\) over \(D.c\)
is finite dimensional. A linear choice of Levi test \(\epsilon f\)
represents \(E(\cdot)(f)\) on \(B\) for every ambient test class \(f\).
For \(f\in K\) it also represents it eventually on the stable
equisingular filter. For any finite basis \(b\) of \(B\) one then has
\[
     E(\delta)(f)=\sum_j [p\delta]_{b,j}\, E(b_j)(f)
\]
eventually, with `rowGermCoord` giving the coordinates.

For each \(f\in K\) and each Levi test class, representation on \(B\)
is equivalent both to eventual representation on stable equisingular
inputs and to eventual representation on the nearby stable rows with
ambient-regular index. The same equivalences hold for vanishing of
\(E(\cdot)(f)\), including on the singular distributions in \(B\).
