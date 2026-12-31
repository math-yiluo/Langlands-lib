# The relative Weil group calculation

`GlobalLift.extension_lift` works on an extension by $C_E$, the idèle class group of a number field, for a normalized cocycle with cohomologically trivial splitting module $B$. The finite group acts on $C_E$ continuously. Give $B=C_E\oplus I$ the product topology with the augmentation ideal $I$ discrete. The ideal $I$ is countable as a subgroup of integral functions on a finite set. The action on $B$ is continuous for each group element, since the twisting term depends only on $I$. The projection to $I$ has stable kernel. The lemma `idele_factor` therefore supplies `Factors` for this projection.

Use `SplittingModule.linearize` and `continuous_linearized` to write the given continuous cocycle into the normalized quotient as $Lu$ with $u$ the universal cocycle and $L$ a continuous equivariant homomorphism. By `lift_equivariant` one can lift $L$ through `InducedCentre.project` to a continuous equivariant homomorphism into the coinduced torus. Composing with $u$ gives a continuous cocycle projecting exactly to the given one. The coboundary in `HasLift` can thus be taken at $1$.

`relative_lift` takes the particular extension from `ClassExtension.representative (c F E)`. Its splitting module satisfies the required acyclicity by `global_trivial` from `Acyclic` under generation and restriction compatibility of $c$.
