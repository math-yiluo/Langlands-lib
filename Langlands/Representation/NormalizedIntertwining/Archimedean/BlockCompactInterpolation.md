# Finite interpolation of weighted compact averages

`Block.exists_finiteCompactInterpolation` fixes a finite left-translation weight \(c\)
on \(K_n\). For an irreducible admissible block \(\pi\), it produces finitely many
points \(x_i\) of the general linear group and vectors \(b_i\) of \(\pi\).
Given a faithful smooth function realization \(E_0\) and any smooth function
realization \(E\) of the compact action and right derivatives of \(\pi\),
the weighted average of \(E(v)(mqa)\) over \(q\) is the sum of the weighted averages
of \(E_0(v)(x_iqa)\), with coefficients \(E(b_i)(m)\). The points and vectors depend on
the block, the faithful realization, and the weight.

Admissibility puts the range of the algebraic compact average in a fixed
finite-dimensional space. Choose the points and vectors by interpolation on its
image under \(E_0\). When \(a\) is compact, each average is evaluation of the same algebraic
average of the compact translate of \(v\), and the finite-dimensional interpolation
identity applies. As functions of \(a\), both sides are smooth realizations of the
right derivative action. Their compact evaluations agree for every vector, so
monic Laplacian relations and uniqueness from compact right jets give equality
for all \(a\). This allows comparison of the two realizations on the translates
that appear in induction in stages.
