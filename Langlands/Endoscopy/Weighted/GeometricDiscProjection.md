# Comparing the two disc models over the geometric curve

Let $X$ be smooth of relative dimension one and separated over a finite field
$k$. Write $\Omega=\bar k$ and $Y=X_\Omega$. Fix a coordinate at each closed
point of $X$. At a closed point $x$ of degree $n+1$, a `BranchChoice` fixes
an embedding of its residue field into $\Omega$. The cyclic ordering of the
embeddings gives `orderedEmbeddings` and hence points `point` of $Y$ indexed
by $i\in\mathrm{Fin}(n+1)$.

`branchDisc` extends the coordinate disc at $x$ along embedding $i$.
Its centre is the corresponding residue point by `CyclicDisc.extended_point`.
Applying the marked coordinate construction gives `branchCoord` at the
corresponding point of $Y$. The formula for `geometricCoordinates` at a
residue point proves `coordinates_point`, so all these choices come from
one coordinate system on $Y$.

`discChange` and `punctureChange` identify the disc and puncture at this
point, evaluated on $\Omega$ itself, with the schemes obtained by projecting
the arithmetic coefficient algebra to factor $i$. Both maps use the marked
disc isomorphisms followed by the corresponding cyclic change of coefficients.
To check the structure map to $Y$, project the family map from the self-test
family to $Y$ and apply `CyclicDisc.extended_map`. Compatibility with the puncture
inclusion follows by composing the marked inclusion square with
`CyclicDisc.untwist_inclusion`.

Assume also that $Y$ is integral and its space is noetherian. For any
coordinate system on $Y$ agreeing with `branchCoord` at the selected point,
`discComparison` and `punctureComparison` express these identifications as
isomorphisms over $Y$ after projection from the family on $Y$. The equality
`comparison_comm` gives the commutative square for the two inclusions in
this over category. This lets one compare extension of sections over the
disc in geometric and arithmetic coordinates.
