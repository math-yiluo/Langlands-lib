# The group centralizer of the assigned signs

Work over the complex numbers with a finite family of planes and the split symmetric form `axisForm` pairing the axes in each plane. For signs $u$ on the planes, `signGroup u` consists of the determinant-one isometries commuting with `signElement u`. We regard this centralizer as a set of matrices in their usual topology.

`blockAxes` orders the axes by their plane signs. Using this equivalence, `assemble` puts a pair of matrices on the diagonal blocks and `extract` reads those blocks. These maps are continuous and their composite in the order of assembly followed by extraction is the identity. Assembly preserves multiplication, transpose and the identity, takes the two forms to the ambient form, and multiplies determinants. These identities follow from the corresponding formulas for `Matrix.fromBlocks` and reindexing both axes by the same equivalence.

`sign_commute_iff` characterizes commutation by exact recovery after extraction and assembly. In the off-diagonal blocks the commutation equation forces each entry to equal its negative. On a diagonal block both sign factors are equal. Consequently `signGroup_eq` identifies the centralizer as the image under assembly of
\[
  \{(A,B)\in \mathrm O(J_+)\times\mathrm O(J_-) \mid \det A\det B=1\},
\]
where $J_+$ and $J_-$ are the two block forms.

`signGroup_component` identifies the connected component of the identity as the image of $\mathrm{SO}(J_+)\times\mathrm{SO}(J_-)$. Each form is symmetric and squares to one. Thus `Langlands.QuadraticForm.component_matrixIsometries` gives the determinant-one criterion on each block. Continuous extraction into each orthogonal group takes the identity component into the corresponding component. Conversely, assembly maps the product of those components to a preconnected subset of the centralizer containing the identity. This argument allows either block to be empty.
