# Weight vectors in an apartment Lie lattice

`LieFiltrationData.lieFiltration_le_of_weight_vectors` gives a test for
containment of a nonnegative-depth apartment Lie lattice in an integral
submodule. For an adjoint-compatible filtration with $2$ a unit in the
valuation ring, it suffices to check the lattice vectors homogeneous for a
generic cocharacter of the maximal split torus.

By `lieFiltration_eq_sup_rootLie` one may check the image of the
centralizer lattice and the root lattices separately. The former has
torus weight zero. By `rootBlockLie_mem_pairWeightSpace` the vector of a
root lattice for $a$ lies, over the field, in the sum of the weight spaces
for $a$ and $2a$. Each torus weight restricts to a cocharacter weight. If
$2a$ is absent from the relative roots its weight space vanishes, since
genericity ensures $2a\ne 0$.

When $2a$ is a root, let $\nu$ be its coroot and let $s=\nu(-1)$. The
pairings of $a,2a$ with $\nu$ are respectively one and two. Thus on a
vector represented by $Y+Z$ in these two weight spaces, the adjoint
action of $s$ gives $-Y+Z$. To use this calculation integrally,
`torus_involution_fixes` observes that $s$ acts on the apartment by a
translation with square the identity. Its displacement in a real vector
space must be zero. Adjoint compatibility now gives stability of the
lattice under $s$.

Subtracting the translate shows that $2Y$ belongs to the lattice. Since
$2$ is a unit, $Y$ and then $Z$ belong to the lattice as well. Applying
the proposed containment test to both summands concludes the proof.
