# Descending the anisotropic open

The construction in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§5.4.7 (p. 97) and §6.1 (p. 104), uses varying marks. A single mark only
sees the parameters regular semisimple at that mark.

`pointedAnisotropicOpen X rs a π x ani` pulls an open of the generically
regular parameter scheme back along `forgetToRegular`. It makes sense over
the ground field for any mark over the parameter scheme. For example, if
`U` denotes this open, the projection from it to the regular base is
`U.ι ≫ forgetToRegular X rs a π x`. This is the map to use for
`Langlands.Ngo.pointedAnisotropicDeltaStratum` when the defect function is
given on the regular base.

## Openness and the induced stratification

`PointedAnisotropicStatement` isolates the following geometric argument.
Over an algebraically closed field take a smooth curve scheme $X$ (smoothness
alone suffices), a parameter scheme $A$ locally of finite type, a family of
sections $a$, and a surjective toral morphism étale above the chosen regular
semisimple open. Then the projections $p_x$ from the pointed schemes, for
all fixed rational marks $x$ of $X$, are étale and jointly cover the
generically regular base $A^\heartsuit$.

Indeed the pullback at each mark is surjective étale over the open of
regularity at that mark. To see that the images cover, it suffices to
test closed points of $A^\heartsuit$, since it is locally of finite type
over the field. At any such point the regular locus in the curve is
nonempty and contains a rational mark.

Let $r:A^\heartsuit\to D$ be integral and surjective and $L$ a subset of
$D$. The intended $r$ is the projection after extending the original
ground field to an algebraic closure. For each mark suppose the pointed
scheme has a finite frontier stratification with a monotone assignment
$i\mapsto (I_i,W_i)$ of subgroup pairs. The geometric comparison required
in the statement is that a geometric point in stratum $i$ maps into $L$
precisely when every $W_i$-fixed vector in a given action is zero.
`VanishingInvariants` expresses this condition using only an action and
a zero element. It applies in particular to the action on a vector space.
For the anisotropic application $L$ is determined by finiteness of the
component group as in §4.10.5 (p. 73). The comparison with this group
is a separate input here.

The conclusion is an open with underlying set $L$. Its inverse image
on every pointed scheme has the stratification on exactly the indices
with vanishing invariants. `RestrictsToIndices` specifies the induced
order up to order isomorphism and the actual labels of all points.
Indeed a larger subgroup fixes fewer vectors, so the selected indices
form an upper set. By the frontier condition the union is open, and
intersecting the closure formula with this open gives the induced
frontier condition. The geometric test determines membership of every
scheme point by taking a geometric lift. Since the $p_x$ are open and
jointly surjective, $r^{-1}(L)$ is open. Its closed complement has closed
image under $r$, equal to the complement of $L$. This descent only uses
the locus, so the stratifications may depend on the geometric ground field.
