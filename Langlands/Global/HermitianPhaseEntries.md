# Entry bounds for rank one Hermitian reduction

`HasFrameEntryReduction` is a sufficient arithmetic condition for
`HasFramePhaseReduction`. Given a positive $t$ and a symmetric real
parameter $z$, it asks for $s\ge1$ and a matrix
$\left(\begin{smallmatrix}p&q\\v&w\end{smallmatrix}\right)$ realized by a
rational phase word. Its entries at the finite places must lie in a fixed
compact set. The four real entries
$$
  (s/t)(p+zv),\quad stv,\quad (st)^{-1}(q+zw),\quad (t/s)w
$$
must have norm at most a fixed $C\ge1$. Both bounds must be independent of
$t$ and $z$. In the real formula each rational entry denotes its base change.

`HasFrameEntryReduction.phase` follows by multiplying the row actions of
`HermitianPhaseWords` and `HermitianWignerPermutations`. After the initial
scale and real shear, apply the rational matrix and then the inverse scale
of parameter $s$. This produces the displayed entries. Submultiplicativity
and the maximum norm give a bound of $2C$ on the resulting real action.
At the finite places only the rational matrix acts. Its image on any compact
set of pairs is contained in the continuous image of that set times four
copies of the compact set of entries. These two estimates give
`HasFramePhaseBounds`. Moving the rational transformation to the other side
of the factorization uses its inverse in the same subgroup.

The existence of matrices with these bounds is an assumption of this result.
