# Dimension bound for type A components

`TypeAComponentDimensionBoundStatement` uses natural numbers for the ranks
of a finite family of derived factors, the dimension of the central torus,
and the ambient rank \(r\). Suppose the derived rank \(t\) is less than \(r\)
and the sum of the central dimension \(s\) and \(t\) is at most \(r\).
The dimension expression \(s+\sum_i(\ell_i^2+2\ell_i)\) is at most \(r^2\).
Here \(\ell^2+2\ell=(\ell+1)^2-1\) is the dimension of a simple factor of
type \(A_\ell\).

The theorem `typeAComponentDimensionBound` sums the termwise inequalities
\(\ell_i^2\le t\ell_i\) to give \(\sum_i\ell_i^2\le t^2\). The hypotheses
give \(s+t\le r\) and \(t+1\le r\), so the dimension expression is at most
\(r+t(t+1)\le r+r t=r(t+1)\le r^2\).

This is the numerical estimate in the \(E_7\) and \(E_8\) cases of the
dimension argument of Platonov and Rapinchuk, *Algebraic Groups and Number
Theory* (1994), §6.8, Lemma 6.32, printed pp. 380–381. In those cases the
upper bounds \(49\) and \(64\) contradict the respective lower bounds \(52\)
and \(77\) from the three parabolic conjugates. The proposition takes the
rank bounds and the type A dimension expression as its arithmetic data.
