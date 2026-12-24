# Generic toral lift of diagonal sections

Use the twisted chart of a diagonal model. Let \(F\) be the fraction
field of its deck invariants, \(E\) that of the chart ring, and \(L\)
a field over this tower. The `projection` from \(\operatorname{Gal}(L/F)\)
to \(\Gamma\) is the deck projection followed by the model's map from
the deck group. It is surjective for normal \(L/F\), by surjectivity of
both factors. It kills \(\operatorname{Gal}(L/E)\) by the description of
the kernel of the deck projection in `DiagonalFunctionField`.

For a tuple of sections, `GenericLift` consists of a regular toral vector
above the generic invariant point and a `ToralGaloisAction` at this
vector. The prescribed action is the composite of `projection` with the
endoscopic root action. The lift also records that some Galois element
over \(E\) acts on the lattice by an elliptic element of the Weyl group
of the endoscopic subsystem.

The theorem `genericLift_nonempty` assumes a separably closed Galois
extension \(L/E\), compatible constant field embeddings, and invertibility
of the ambient Weyl order in the constant field. For any tuple satisfying
`Jet.Sections`, the gluing condition and auxiliary prescription give
elliptic monodromy by `monodromy_of_sections`. This supplies a lift and
its regularity. The endoscopic chart matches the prescribed action and
the endoscopic subsystem is stable. Equivariance of the generic invariant
point follows from compatibility of the sections. Hence `galoisAction`
from `QuotientGaloisAction` constructs the corrected representation.
Since `projection` is trivial over \(E\), `elliptic_element` gives the
required element in the action.
