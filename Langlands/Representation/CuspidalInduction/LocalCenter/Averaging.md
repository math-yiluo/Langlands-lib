# The averaging system

For a field $κ$ and a geometry `D`, `System.averaging D κ b l`
selects at every point the irreducibles on which the strict subgroup at
depth $b$ acts trivially. Its support is the entire space. This construction
uses the trivial representation on a universe lift of $κ$. The proof of
`unit_simple` generalizes the argument for the complex trivial object in
`Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof`.
The lifted module has dimension one, so its subrepresentations are zero
or the whole space. Mapping the lifted unit to any nonzero vector in a
simple trivial representation gives an isomorphism by Schur's lemma.
This proves finiteness up to isomorphism. Trivial action transports under
conjugation and persists on restriction, where the same vector argument
supplies the face condition.

For a topological group $G$ and compact open subgroup `A.H` of invertible
pro-order over $κ$, `Sel.act_trivialClass` identifies the action on the
restriction of a smooth $G$-representation with normalized averaging over
`A.H`. Here $G$ lies in `Type u`, $κ$ in `Type uk` and the representation
space in `Type (max u uk)`. The theorem takes `CompactSpace A.H` as an
instance. The calculation uses `IsotypicAverage` on the images of maps
from simple modules. Averaging fixes these images for trivial action
and kills them otherwise. `Components.ext` extends the equality to the
whole representation, without any finite rank assumption.
