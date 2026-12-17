# Reindexing the two weighted descent sums

`DescentReindexStatement` isolates the finite summation in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§6.2–6.3, pp. 158,
163–164. The hypotheses on the two maps are (13). The two conclusions
are the expansions (16), for arbitrary complex values of the stable
functions. In particular this step does not compare the stable functions.

For a centre diagram \(D\), write \(i_D(q)\) for
`EndoscopicLifts.coefficient` at the elliptic lift \(q\). In the barred
sum the diagram \(B_L\) varies with the Levi \(L\). In the epsilon sum
the possible Levis form a type \(\epsilon(q)\) over the lift. With
determinants \(d_I(L)\), \(d_J(q,L)\), the unrestricted sums are
\[
 I=\sum_L d_I(L)\sum_p i_{B_L}(p)s_I(L,p),\qquad
 J=\sum_q i_D(q)\sum_{L\in\epsilon(q)} e(q,L)s_J(q,L).
\]
Here \(p,q\) range over elliptic lifts. The stable coefficient
`stableDescentCoeff` follows §5.6, p. 157. With \(Z_L=Z(q,L)\),
\[
 e(q,L)=\frac{d_J(q,L)}
 {[Z_L\cap D.M':D.\mathrm{induced}(q)]}.
\]
The formal denominator is the relative index, so the lower subgroup
is intersected with the upper one. In the intended application it is
already contained there, and when \(d_J\ne0\) the index is finite.
The formula gives zero for \(d_J=0\) even if the index is infinite.
The reindexing itself needs no inclusions or index finiteness.

The target of each map omits the terms with zero determinant. The
map \(e_I\) from the finite common set \(C\) is surjective and has
fibre size \(n(L)\) at \((L,p)\). Thus each occurrence in the first
expansion carries \(d_I(L)i_{B_L}(p)/n(L)\). Surjectivity gives a
positive divisor on this support. The map \(e_J\) is bijective, so
each term of the second expansion keeps \(i_D(q)e(q,L)\). The centre
and Levi constructions giving these maps and fibre sizes in §6.3
are separate from the finite summation statement.
