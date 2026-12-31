# Extension of constants on a geometric disc

`Langlands.Ngo.Local.DiscDefectExtensionStatement` compares the local
invariants used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.7, especially (3.7.4) and Proposition 3.7.5 on p. 47. This derived
comparison lets a dimension estimate over an extension of the residue
field be read over the original geometric disc.

Let $K\subset L$ be algebraically closed fields. Fix a finite reduced
based root datum with finite free character and cocharacter lattices,
and assume `GoodCharacteristic` over $K$. Let $a$ be an arc over $K$
with nonzero root discriminant, and $a'$ an arc over $L$ that evaluates
each invariant extended from $K$ by applying $K\to L$ coefficientwise
to its value at $a$. Assume the cameral algebra for $a$ is finite over
$K[[t]]$.

The cameral algebra for $a'$ is finite over $L[[t]]$. The root
discriminant orders and the Lie defect dimensions of the two arcs
agree. The latter are the dimensions of the Weyl invariants in the
normalization quotient tensored with the toral Lie algebra. For any
choices of geometric generic cameral lifts with free Weyl orbits stable
under inertia, the two conductors also agree. The conductor measures
the codimension of the inertia fixed subspace of the toral Lie algebra.
