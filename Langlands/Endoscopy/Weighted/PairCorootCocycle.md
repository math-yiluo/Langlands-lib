# A cocycle for the nonsquare coroot class

This specializes the unramified uniformizer calculation to the exceptional
pair in Halleck-Dubé, Lemma 16.21, pp. 159–160. The chosen `pairFrobenius`
is an absolute arithmetic Frobenius lift. Its restriction is precisely
`positionFrobenius`, since both induce the cardinality power map on the
residue field of the inertia fixed field and that residue action is faithful.

Assume the regular toral point $Z$ has values in the inertia fixed field
and the Weyl group order is invertible in the separable closure. In an
aligned centralizer chart, `unramified` shows that inertia fixes the
characters. Indeed, the pinned action is trivial on inertia, leaving a
Levi Weyl action fixing the regular point. Uniqueness in
`ToralGaloisAction.unique` makes this the identity.

Suppose the Levi roots are stable under their reflections and the pinned
Galois action. Let the squared value of the exceptional root be nonsquare
in the ground field. Then `moved` shows that the chosen Frobenius moves
the root value, by the fixed point criterion on the inertia fixed field.
By `action_oriented`, inertia fixes the oriented coroot $\lambda$ and
Frobenius negates it. If the index of a rational class $c$ equals
`corootClass i 1`, `coroot_cocycle` constructs an inertia-trivial
representative of its centralizer invariant with Frobenius value
$(-\lambda)(\varpi_F)$. The proof applies `InertiaFixesCharacters.cocycle`
to $-\lambda$, uses `mk_neg_oriented` in full coinvariants and cancels the
torus class isomorphism.
