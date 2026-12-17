# Descent of the anisotropic open

`anisotropicDescent` proves
[`AnisotropicDescentStatement`](AnisotropicDescent.md). The geometric
criterion is that of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.10.5 (p. 73). Varying the mark as in the first paragraph of §6.1
(p. 104) gives the open on the original generically regular base.

## Changing the base

Write $D$ for the original generically regular base and $Y$ for the
corresponding open after the change of ground scheme. By
[`parameterBaseChange`](ParameterBaseChangeProof.md) the changed
parameter respects the original parameter under the projection of
coefficient spaces. The square of
curve families is cartesian, as is the square of regular inclusions
with top map $r:Y\to D$. Since the parameter scheme was pulled back
along the integral surjection of ground schemes, $r$ is integral and
surjective.

Fix a rational mark $x$ on the changed curve. Let $P_x$ be its pointed
space and $g:P_x\to D$ the composite of the forgetful map to $Y$ with
$r$. The commutativity of the regular square lets
[`pointedCentralizerComparison`](PointedCentralizerComparisonProof.md)
restrict the comparison of families to
one over $g$. The given isomorphism of $J'$ with the pullback of $J'_0$
then identifies the neutral centralizer on the pointed family with the
pullback of the original neutral centralizer. The first conclusion of
[`neutralStalkTransport`](NeutralStalkTransportProof.md)
gives a bijection on Picard components at $z$
and $g\circ z$ for each geometric point $z$ of $P_x$, using the same
field on both curves.

## Computing the neutral stalk

Let $(I,W)$ label the stratum of $z$. The proof uses the stalk part of
the description in Ngô §§5.5.1–4 (pp. 98–99) directly from the neutral
formula of Proposition 4.10.3 (p. 72). In `neutralStalkOfDualImage`,
the neutral model supplies a surjection $q_z$ from the lattice $N$ to
the geometric group of components. The characters factoring through
$q_z$ are precisely the $W$-fixed characters. Over the algebraically
closed characteristic-zero character field, `cocharacterRelations`
identifies their common kernel both with $\ker q_z$ and with
`neutralRelations` at $(I,W)$, the kernel of $N\to N_W$.

On the other hand, `componentSheaves` applied to the monotone labels
gives a presentation of the neutral quotient sheaf at $z$. Evaluating
on the identity étale object with its lift $z$ gives a surjective germ
map from $N$ to the stalk with the same kernel. The first isomorphism
theorem for these two maps therefore identifies the stalk with the
components on the pointed curve. Composing with the previous bijection
gives `NeutralStalkComparison` over $g$. This argument only needs the
neutral part of `PointedPicardFormulas` and uses no comparison of the
full centralizer with a pullback.

## The descended open

Apply [`anisotropicOpen`](AnisotropicOpenProof.md) to $r$, these stalk
comparisons for all marks, and the assumed equivalence on the original
curves between anisotropy and finiteness for $J'_0$. This yields a
unique open of $D$ detecting anisotropy on all geometric points. On
every $P_x$ its inverse image selects precisely the strata with $N^W=0$,
with the induced order and labels as in §5.4.7 (p. 97). The map $r$
above witnesses the required cartesian square and both morphism
properties for this restriction formula.
