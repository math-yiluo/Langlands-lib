# Smooth affine charts of a diagonal pencil

`DiagonalChart K ι` consists of two families \(a_i,b_i\) in a field \(K\)
with \(a_i\ne0\) and \(a_i b_j-a_j b_i\ne0\) for \(i\ne j\).
For finite \(\iota\) and a natural number \(n\) invertible in \(K\),
`DiagonalChart.smooth` proves smoothness of the algebra
\[
  K[t,(z_i)_{i\in\iota}]\big/(z_i^n-a_i-b_i t^n)_{i\in\iota}.
\]
This common form comes from the two affine charts of the homogeneous
equations \(z_i^n=x^n+c_i y^n\) with distinct nonzero \(c_i\).
On \(x=1\) use \(a_i=1,b_i=c_i\), and on \(y=1\) use \(a_i=c_i,b_i=1\).

`Coord` is the displayed quotient. `z_pow`, `lift` and `hom_ext` identify
maps from this algebra with solutions. The finite sets of variables and
relations give finite presentation. To prove formal smoothness, take a
commutative \(K\)-algebra \(B\) and an ideal \(I\) with \(I^2=0\).
Given a solution modulo \(I\), choose arbitrary lifts \(t,z_i\) and put
\[
  r_i=a_i+b_i t^n,\qquad e_i=r_i-z_i^n\in I.
\]
The \(r_i\) are pairwise coprime in \(B\), since \(b_jr_i-b_ir_j\) is a
unit. There exist \(v,w_i\in I\) with
\[
  v=e_i/a_i+r_i w_i\quad\text{for every }i.
\]
Indeed, suppose \(v\) solves the congruences for a subset with product
\(P\) of its moduli. For a new index \(j\) take \(cP+dr_j=1\).
Adding \(cP(e_j/a_j-v)\) to \(v\) enforces the new congruence, preserves
the earlier ones and keeps all the resulting multipliers in \(I\).

Set \(u_i=v-a_iw_i\) and replace \(t,z_i\) by
\(t(1+v/n),z_i(1+u_i/n)\). Every correction reduces to the original
coordinate modulo \(I\). Since \((1+w/n)^n=1+w\) for \(w\in I\), the
corrected powers satisfy
\[
  z_i^n(1+u_i)=r_i-e_i+r_i u_i
              =a_i+b_i t^n(1+v).
\]
This gives the required lift over \(B\), including where some \(z_i\)
vanishes modulo \(I\).
