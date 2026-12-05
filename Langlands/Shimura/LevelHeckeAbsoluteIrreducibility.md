# Absolute irreducibility and the action of the algebraic level Hecke algebra

For an admissible representation over a characteristic-zero field that is
irreducible over the algebraic closure, `LevelHeckeAbsoluteIrreducibilityStatement`
gives two conclusions. At a compact open level with nonzero fixed vectors,
the Hecke action surjects onto all linear endomorphisms of the fixed vectors.
The representation is irreducible after every extension of the coefficient
field.

`surjective_hecke_action_of_absolute` first applies the simple fixed-vector
module result over the algebraic closure. Admissibility and the fixed-vector
base-change equivalence give finite dimension there. Schur's lemma over the
algebraic closure identifies the module endomorphisms with scalars. Jacobson
density then realizes an arbitrary linear endomorphism by matching it on a
finite basis. The coefficient-changed Hecke functions span the larger Hecke
algebra, and `fixedVectorsBaseChangeEquiv_hecke` identifies their actions with the
base-changed endomorphisms. Faithfully flat descent now gives surjectivity of
the original action. `surjective_hecke_action_baseChange` uses the same
compatibility to carry surjectivity to any extension.

`isIrreducible_baseChange_of_absolute` chooses a nonzero vector in a
subrepresentation and an arbitrary vector in the scalar-extended representation.
A compact open subgroup contained in both open stabilizers fixes these two
vectors. The surjectivity result for this subgroup realizes a rank-one map
sending the first vector to the second. Its Hecke action is a finite sum of
translates and preserves the subrepresentation. Thus the subrepresentation
contains every vector.

The fixed-vector argument uses the simplicity criterion for smooth
representations in David Renard, *Représentations des groupes réductifs
p-adiques*, French version dated 9 July 2026, III.1.5, Theorem (i),
printed pp. 60–61.

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §1, p. 655, chooses an isolating Hecke
function acting by a nonzero scalar on the selected constituent and normalizes
its trace there to one; on a fixed space of dimension `d` this is the operator
`d⁻¹ · id`. The full Hecke image proved here is a derived input: it lets a
trace argument on the Harris tower prescribe any trace-one endomorphism of the
selected fixed space, for example a rank-one projection.

`surjective_action_of_simple_of_isAlgClosed` gives the full endomorphism algebra as the image of the action on a finite-dimensional simple module.
