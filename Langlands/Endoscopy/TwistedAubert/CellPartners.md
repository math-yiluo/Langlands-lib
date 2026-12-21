# Partners of geometric cells

For the geometric pieces in AGIKMS §4.3, pp. 85–86, the target rows are
reflected and the inducing columns are paired. This module realizes that
operation on **all** the cells, in the order of any chosen enumeration.

Let \(B\) be the source shape, \(C\) the target shape and \(\sigma\) the
permutation given by `ColumnOrbits`. Each paired column has the same
width as its partner. Hence `coordinates` carries the coordinate at a given
position of column \(i\) to the same position of column \(\sigma(i)\).
Both this permutation \(u\) and its inverse act by \(\sigma\) on block
indices.

Write \(r\) for reversal. The map `reflectCell` takes the minimal
representative of the double coset of \(rwu^{-1}\). For symmetric \(C\)
this is an involution. Indeed, if the chosen representative has the form
\(c r w u^{-1} b\) with \(c\in W_C\) and \(b\in W_B\), the second
operation gives the double coset of
\[
  (r c r) w (u^{-1} b u^{-1}).
\]
The left factor preserves target blocks by symmetry, and the right
factor preserves source blocks because \(\sigma^2=1\). Uniqueness of
minimal representatives proves `reflectCell_twice`.

At a stable cut, symmetry follows from stability. The permutation
`partner` transports `reflectCell` to the finite index set of the
enumeration. `partner_twice` and `partner_coset` give its involution
law and the double coset of each partner.
