# Action on grades after a valuation shift

Let $h$ be a torus point with the root valuations prescribed by a rational
position $v$, as in `FacetValuationShift`, and let $M$ be an origin model.
The full fixer at $v$ has a reduction `M.fixerReduction` obtained by
conjugating by the chart point of $h$ and reducing at the origin.

`Inherited.At.gradePerm_eq_of_fixerReduction` says that two members of the
full fixer with the same shifted reduction have equal permutations on
every grade of the given compact. `Inherited.At.fixerReduction_fixes_toral`
says that if one of them fixes a purely toral grade vector at a depth with
denominator prime to the residue characteristic, its shifted reduction
fixes the expansion of that vector in the split Lie algebra. Neither
assertion restricts the denominators of the values of $v$.

## Comparing coordinates

The argument adapts the scaled-coordinate comparison of
`FacetOriginEquivariantProof`. For a depth $d$, choose any scalar $c$ in
the separable closure with value $d$. Transform a vector in the lattice
by extending scalars, applying the adjoint action of the chart point of
$h$ and dividing by $c$. Its split coordinates are integral at the
origin. The toral coefficients have been divided by $c$, and the
coefficient on a root $\alpha$ by $c/\alpha(h)$, whose value is
$d-v(\alpha)$.

For either type of coordinate, reduction after division is zero precisely
at the strict bound. This follows from the criterion for a zero residue
in the valuation ring and the kernel formula for graded reduction.
Applying the criterion to differences shows that equal scaled residues
imply equal original leading terms. This argument permits an arbitrary
leading unit in each divisor.

## Comparing actions

The shifted group element acts on the transformed vector by conjugation
of the original action. The origin model's adjoint compatibility therefore
identifies the expansion of the transformed output residues with the
action of the shifted reduction on the expansion of the input residues.
If the reductions of two group elements coincide, injectivity of the
split expansion gives equality of the transformed output residues.
The comparison of differences gives equality of the original leading
terms. Surjectivity and equivariance of the compact's reduction on
lattice vectors give the equality of permutations.

For a purely toral grade vector at tame depth, take $c$ to be the
specified framed power at $d$. On toral coefficients the residues now
agree with the graded reduction by `OriginCoords.reduces_normalized`.
The root entries stay zero by the strict-bound criterion. When the
original grade is fixed, the same calculation applies to the output,
so adjoint compatibility gives the stated fixation in split coordinates.
