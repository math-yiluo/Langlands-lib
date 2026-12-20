# Transfer from the compact model

For bounded linear maps $J:H\to F$ and $R:F\to H$, `kpModelCompression`
sends a family $S_x$ of operators on $F$ to the family $R S_x J$ on $H$.
It is linear over the complex numbers. The maps may for example be an
isometric inclusion into a compact model and its adjoint.

`kpModelCompression.rapid` proves that this operation preserves membership
in `kpRapidHilbertSchmidt`. A sum over a Hilbert basis bounds the
Hilbert–Schmidt norm of $R S$ by $\|R\|$ times that of $S$. Applying this
bound after taking adjoints handles the right factor with constant
$\|J^*\|$. Preservation of the Hilbert–Schmidt norm under taking adjoints
follows from `hilbertSchmidtProductTrace` applied to an operator and its
adjoint, with `traceIn_adjoint_comp_re` on both spaces.

`IsKPRapidAtLevel.of_model` applies the bound when the ambient model is a
vector-valued $L^2$ space on a compact probability space. For each
archimedean test it assumes a `SchwartzModelKernel` and a bounded linear
fibre map acting by Hilbert–Schmidt operators on smooth tests supported in
the prescribed compact set. For each parameter, the model row formula for
the embedded smoothed action need only hold almost everywhere on each
vector in a set with dense linear span. The recovery map $R$ must undo $J$
on the outputs of the smoothed action. These conditions give the operator
identity by continuity on the dense span, and `kpRapidHilbertSchmidt_of_model`
gives the ambient bound. This is a criterion for `IsKPRapidAtLevel` that
leaves identification of the kernel in a representation to the application.
