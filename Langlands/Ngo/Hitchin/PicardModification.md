# Interpolation by modification

Ngô, *Le lemme fondamental pour les algèbres de Lie* (Publ. Math. IHÉS
111, 2010), p. 98, Proposition 5.5.1, interpolates the cocharacter maps of
Proposition 4.10.3 on the pointed base. `PicardModificationStatement`
extracts the gluing and comparison steps. It is formulated for a parameter
family $a$ over $A$, a smooth commutative group $J$ on the coefficient
space, and a group $M$ of labels. The specialized groups are assumed affine
over the geometric curves. On the whole curve family the centralizer need
only be an open subgroup of an affine group.

`ModificationSquare` consists of an open immersion, an étale neighborhood
which is an isomorphism over the reduced closed complement, and their
fibre product. The square is taken on the curve family itself. For each
$m\in M$ one specifies a section $g(m)$ of the centralizer on its overlap.
In the cocharacter construction the two pieces are the complement of the
mark and an étale neighborhood of it. The transition is the cocharacter
evaluated at a parameter invertible on the overlap.

`testTransition` pulls the section back to the curve over a test and uses
the canonical comparison of iterated pullbacks of the group.
`IsTestModification` then uses the equation of `FppfTorsor.IsModification`
with the étale frame equal to the translate of the open frame. The hypothesis
`GivesGeometricClasses` says that at each geometric parameter $p$ every
torsor satisfying this equation for $m$ has the prescribed class $q_p(m)$.
It imposes no existence assumption on the torsors. Choosing the transitions
and computing those individual classes are separate geometric inputs.

The first conclusion gives a torsor on the entire curve family for each
label, with this transition, whose restriction to every étale test has
exactly the geometric values given by the label. The second assumes a
smooth rigidified representation at a mark with geometrically connected
group and surjectivity of the $q_p$ with specified kernels having open
relation loci. It gives `EtaleFamilyComponents.Realizes` for the quotient
sheaf. In particular the stalk identifications respect the projected
labels, and evaluation on all geometric lifts identifies sections with
assignments induced étale locally by actual torsor families. Additivity is
asserted at the level of the geometric maps and sheaf comparison.
