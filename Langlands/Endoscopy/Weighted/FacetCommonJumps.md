# Common depth-zero jumps for simple relative roots

`CommonJumps.exists_common_jumps` starts with a rational position of a
transport realized in two charts, each containing a maximal split torus.
It constructs another rational position and a generic cocharacter for each
torus. For every simple relative root determined by either cocharacter, its
rational Lie weight space contains a vector satisfying the split bound at
depth zero and failing it at every positive rational depth. This is the
predicate `Chart.HasSimpleJumps`, applied at the same point for both groups. The result concerns the Lie
filtrations. Producing rational normalizer elements is a separate question.

## Choosing the position in one field

Write $r$ for the restriction from the common character lattice to the
character lattice of the chosen maximal split torus, as constructed in
`FacetSplitTorusFactor`. For a vector of weight $\alpha$, every nonzero
root coordinate has label $c$ with $r(c)=\alpha$. Indeed,
`SpecialTame.weight_coords` gives equality of pairings against every
cocharacter, and these pairings separate the characters of a split torus.
For a nonzero weight the toral coordinates vanish.

Fix a generic cocharacter and an initial position $v$. For each simple
relative root $\alpha$, choose a nonzero rational Lie vector of weight
$\alpha$. By `SpecialTame.exists_depth`, some root coordinate $c$ of this
vector determines its depth $d_\alpha$ at $v$. The rationalized simple
relative roots are linearly independent by
`HasRelativeRootSystem.linearIndependent_simpleRelativeRoots` applied to
`relativeRootSystem`. The lemma `prescribe` constructs a functional on their
span taking the values $-d_\alpha$ and extends it to the full rationalized
character lattice. Call the resulting rational direction $u$.

The point $w=v+u\circ r$ still solves the affine equations. In fact, each
cocharacter of the split torus gives an invariant direction by
`Chart.inApartment_restrict` and `Chart.InApartment.weight_transport`, so
$r$ is invariant. For every label $b$ restricting to $\alpha$ the new
threshold at zero is

$$-w(b)=d_\alpha-v(b).$$

The chosen vector thus satisfies the depth-zero lattice condition at $w$,
with equality at $c$. The kernel formula for the graded reduction says
exactly that the coordinate at $c$ of its leading term is nonzero. By
`fixedGrade` this leading term belongs to `t.grade w 0`.

## Matching simple roots

`match_direction` transfers a cocharacter to the second torus with the same
integral functional on the common lattice. The first chart makes the
functional invariant, `Chart.Realizes.exists_inApartment` descends it in the
second chart, and `Chart.InApartment.exists_cocharacter` realizes it on the
second maximal split torus. Applying this in both directions gives equality
of the kernels of the two restriction maps. Thus the restrictions satisfy
the same equalities, including sums and comparisons with zero.

The nonzero restrictions of chart roots are precisely the relative roots by
`Chart.mem_relativeRoots_iff`. Matched directions have the same pairings, so
genericity and positivity transfer. A decomposition of a positive root into
two positive roots would transfer as well. This proves `match_simple` using
the definition in `StandardParabolic`, which allows nonreduced systems.

## Recovering rational vectors

`jump_of_grade` applies `liftGradeStatement` to a common grade element whose
coordinate at $c$ is nonzero. The lift can have other weights.
`project_weight` extracts the component of weight $r(c)$ by induction over
the sum of the rational weight spaces, using
`isInternal_weightSpace_of_isSplitTorus`. All coordinates of this weight
are preserved and the other root coordinates vanish. The toral coordinates
vanish as well. The projection still satisfies the depth-zero bound and the
equality at $c$ rules out every larger depth. `Chart.Coordinates.splitBound_iff`
converts this back to the geometric bound on a rational vector.

The argument uses the common grade of `FacetDescent` in each field. Its
transfer needs no field map between the two local fields and no choice of
identification between their rational Lie algebras.
