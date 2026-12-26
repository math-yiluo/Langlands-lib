# Proof of the component lattice criterion

`latticeStabilizer` proves `LatticeStabilizerStatement`. The forward
implications follow from `geometricStabilizer`. The two converse steps
separate the group calculation from the geometry of the stabilizer fibre.

## From freeness to bounded components

Write \(c:P\to B\) for the component projection and \(L\subseteq P\)
for the lattice. By `neutralPoint` every element of the kernel has finite
order. If \(g,h\) stabilize \(x\) and their components agree modulo \(c(L)\),
choose \(l\in L\) with \(c(g/h)=c(l)\). Some positive power of
\((g/h)/l\) is trivial, so the same power of \(l\) fixes \(x\). Freeness
and torsion-freeness give \(l=1\), whence \(c(g)=c(h)\).
Thus `finite_image` injects the stabilizer's component image into the
finite group \(B/c(L)\).

## From bounded components to a quasi-compact fibre

`pointComponents` identifies component classes with connected components
of the geometric group. Its identity component is compact by base change
of the quasi-compact neutral group in `neutralPoint`. Every component
contains a rational point over the algebraic closure. Translating by that
point covers the component by the image of the compact identity component.
As the component is closed, it is compact.

The stabilizer fibre embeds as a closed subscheme of this group by
`isClosedSubgroup_fibreHom`. For each closed point of the fibre,
`fibre_component` takes the corresponding section over the algebraic
closure and projects it to the stabilizer scheme. Naturality of the action
shows that its group coordinate fixes \(x\). The first pullback projection
identifies this coordinate with the given point's image in the geometric
group under the coefficient equivalence.

Consequently the closed points land in a finite union of compact
components. The fibre is locally of finite type, so every point specializes
to a closed point. The components of the locally Noetherian geometric group
are open, and hence the same union contains the entire image.
`compact_of_components` pulls the union back along the closed embedding.
The fibre is compact, which gives quasi-compactness over the field.
