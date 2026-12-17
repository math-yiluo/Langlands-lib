# Bounded projective stages of the lattice functor

`Langlands.GroupScheme.Loop.latticeProjective` proves
`LatticeProjectiveStatement`. This is a construction of the bounded models
of the lattice functor in the setting of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §3.1, p. 39.
Ngô describes the framed functor on Noetherian affine tests and identifies
the general linear group’s field points with lattices. Here the symmetric
bounds give an explicit presentation of the lattice functor over every
field, on all commutative test algebras, including nonreduced ones.

## The scheme at a fixed bound

Write $D=A[[t]]$ for the power series ring of a test algebra. For
$t^n D^r \subseteq L \subseteq t^{-n}D^r$, keep the image of $L$ in
$t^{-n}D^r/t^nD^r$, with coefficient blocks in degrees $-n$ through
$n-1$. Multiplication by the variable induces the shift matrix there.
`stageEquiv` identifies these lattices with invariant submodules having
projective quotient. Indeed, stability follows by multiplication, and
`existsUnique_truncate` gives the unique bounded disc submodule above any
stable submodule. The projective quotient condition is equivalent to the
lattice condition by `latticeCriterion`. The matrix commutes with scalar
extension by `shift_map`, and naturality of the equivalence follows from
`truncate_extend`.

Apply `Langlands.Grassmannian.InvariantSummand.projective` to this shift.
The resulting scheme represents the entire stage, allowing the ranks of
summands to vary locally. To obtain projectivity of its structure map,
compose its closed immersion into polynomial Proj with
`Stacks.ProjectiveCohomology.projModelIso`. The comparison respects the
projection to the base, as required by `IsProjectiveMorphism`.

## The closed transition

Inside the window for $n+1$, the lower coordinate space is the last
block and the upper coordinate space consists of all blocks except the
first. By `previous_bound`, containing the lower space and lying in the
upper one is equivalent to satisfying the bound $n$. The invariant
summand theorem represents these two conditions by a closed immersion.
Consequently its source and the scheme at $n$ have equivalent affine test
points. The equivalence is natural because their maps into the larger stage
agree with widening the bounds and the closed immersion is a monomorphism.

For clarity, `iso_tests` implements the needed form of Yoneda. Given a
natural map on affine test points, use the essential image and full
faithfulness of `algSpec` to define the map on affine charts. The maps
agree on overlaps by testing on affines. Glue the maps, then pull back the
cover along an arbitrary affine test point to verify the prescribed value.
Affine tests also detect equality by the affine cover of the source. Lifting
the inverse transformation therefore gives an inverse morphism. Composing
this isomorphism with the coordinate closed immersion gives `transition`.

Finally take the inverse of the representing equivalence at each stage and
forget the bound. This gives injective natural point maps with exactly the
prescribed ranges. They commute with the transitions by construction and
exhaust the lattice functor by `latticeBounds`.
