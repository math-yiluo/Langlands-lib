# The unsigned action on open-cell sections

`cuspidalOpenCell` proves `CuspidalOpenCellStatement`. Take the coefficient
map $i$ from `CellMap.coefficient` and apply `CellMap.induce` with the
reversed shape and the shape reconstructed from the original cuts. The two
agree by symmetry and the cut equivalence. This gives a GL intertwiner $j$
from the reversed induction into the indicated term, with
$(jv)(g)=i(v(g))$. If each value of a section is represented by a vector
supported on the open cell, the range assertion for $i$ applies at each
point. The smooth lifting assertion for $j$ then gives a single preimage
of the whole section.

To check the operator, `GLComplex.onTerm_eval_mk` uses `RowOrbits.reverse_cuts`
to identify the reflected cut with the given cut. Inserting a section into
one coordinate and projecting back at this equal index preserves the
equation for its value. The unsigned pullback consequently takes a Jacquet
value $[y]$ at $g$ to $[Sy]$ at $\theta g$ by the defining formula of
`coefficient` on quotient classes.

Write $T$ for the reversed intertwiner. Its identity evaluation property
and the action by right translations give
$(Tv)(\theta g)=R A R^{-1}(v(g))$. Choose the simultaneous representative
$y$ from `CellMap.coefficient` at $t=v(g)$. Both the unsigned operator
applied to $jv$ and the section $j(Tv)$ have value $[Sy]$ at $\theta g$.
Surjectivity of $\theta$ gives equality everywhere. This argument concerns
the unsigned term operator. The orientation factor belongs to the action
on the whole degree of the cut complex.
