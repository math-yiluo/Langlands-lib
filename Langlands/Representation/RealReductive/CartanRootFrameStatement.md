# Root coordinates for a θ-stable Cartan

`Langlands.RealReductive.CartanRootFrameStatement R` asserts the existence of a `CartanRootFrame` for each θ-stable Cartan subalgebra $h$ of $R$. This is an internal coordinate form of the Cartan root decomposition and root multiplicity theorem. It supplies the grading assumptions for `AdjointFlagSectionsStatement`.

The frame is a complex basis of the complexified Lie algebra, indexed by `Fin` of its complex dimension. Its labels are real-linear forms $h\to\mathbb C$. The space of weight $\alpha$ is exactly the subspace supported on coordinates with that label. Each nonzero root occurs once. The zero weight can occur more than once. The Cartan subgroup fixes the zero-weight vectors and acts on each other basis vector by its determinant root character.

Some real linear functional on the space of labels separates the finitely many distinct labels together with zero. For **every** such linear functional, even without separation, the resulting real weights grade the Lie bracket and the complex dagger maps the strictly negative part into the nonnegative part.
