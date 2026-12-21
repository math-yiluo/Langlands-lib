# The generic socle of an ordered cuspidal induction

To apply the standard induction in AGIKMS §4.1 one needs an inclusion of
the tempered input. `Columns.SameSupport` compares its irreducible
class's supercuspidal support, with multiplicities, to the cuspidal
content of the columns. `sameSupport_of_subquotient` proves this
condition if the input is known to occur as a subquotient of the
given induction.

For positive degree, `ordinary_embedding` assumes the support equality,
irreducibility and a nonzero Whittaker functional. Finite length gives
admissibility. By Zelevinsky socle exhaustion the input is the socle of
an ordered segment product. Genericity forces every segment to have
length one. Consequently the multisegment is recovered from its
cuspidal content by replacing each occurrence by a singleton segment.
This follows by induction on the multiset and holds also for the
prescribed column product. The class support formula and `SameSupport`
therefore identify the two multisegments.

Independence of the ordered product of segment socles now transports the
socle injection into the prescribed product. The column equivalence
transports this injection into the chosen model of the middle term.
For the canonical topology, `embedding` uses `Embedding.ofWhittaker`
to get a twisted embedding when both operators fix nonzero Whittaker
functionals for the same character and the automorphisms agree.
