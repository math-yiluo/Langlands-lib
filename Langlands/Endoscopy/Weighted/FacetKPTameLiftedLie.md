# From the lifted groups to positive-depth Lie descent

`IntegralModel.retarget` changes the identification of the generic fibre
of an integral model. Applied to the smooth apartment models, this gives
the reduction `kpLieTameDescentPositiveDepth_of_liftedGroups` of
`KPLieTameDescentPositiveDepthStatement` to `TameLiftedGroupsStatement`.
The reduction uses the given tame building embedding and both adjoint
compatibility hypotheses.

The mathematical inputs are the unramified description of smooth group
models, tame building and group descent, and the description of the Lie
lattices in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§9.8.2, §12.9.1, Theorem 12.9.2 and Proposition 12.9.4 (pp. 463–465), and
§§13.3.1, 13.3.3 (pp. 470–471). For the related fixed-point argument see
also Kaletha–Prasad, *Corrections and additions to Bruhat–Tits Theory: A New Approach* (1 November 2024), PDF p. 48, on the placement
of a sentence in the statement of Proposition 12.8.5. The reduction uses the
Library's comparison of tangent lattices of smooth models.

## Models and translations

Write $K=F^{\rm nr}$ and $L=l^{\rm nr}$. A point over $F$ can be written
$g\cdot x$ for an apartment point $x$. The apartment model at a nonnegative
depth $r$ is the constructed smooth Moy–Prasad model. Its Lie lattice is the
span in `kpLieFiltration` by `moyPrasadLieSpan`. Its base change to
$\mathcal O_K$ is smooth, with integral points equal to the minimal
congruent group in the chosen unramified apartment lift.

For a domain $R$ with fraction field $D$, let $M$ be an integral model of
$G/D$ and let $j:G\simeq H$ be a group scheme isomorphism over $D$.
`M.retarget j` keeps the integral group and postcomposes the
generic-fibre identification with $j$. The lemma `IntegralModel.isSmooth_retarget`
gives smoothness for the resulting model when $M$ is smooth.
The identity of the integral group gives a compatible model isomorphism
`transportIso`. By `IntegralModel.retarget_integralPoints`, the integral
points become the image subgroup under $j$.
For affine groups, applying `Hom.map_lieLattice_le` in both directions gives
the corresponding Lie membership equivalence `mem_transportModel`.

At $g\cdot x$, the building filtration is the adjoint image of the apartment
filtration. Thus membership of $X$ amounts to membership of
$\operatorname{Ad}(g^{-1})X$ at $x$. Extend this last vector to $K$ using
`baseChangeMap_mem_lieLattice_baseChangeUnramified_iff`. The differential of
conjugation by $g_K$ takes it to $X_K$ by naturality of coefficient
extension. `mem_at_translate` includes a further generic isomorphism, which
will identify the upper generic fibre with the scalar extension of the lower
one. The same reasoning applies independently at the upper point $h\cdot z$.

## The two field towers

`exists_tameLiftedFields` supplies compatible towers $F\to K\to L$ and
$F\to l\to L$. It gives cyclic Galois degree $e$ for $L/K$, the normalized
order comparison and the finite projective extension of integer rings.
`compare_extensions` applies `GenericLie.baseChangeMap_tower` to both paths.
The identification $(G_l)_L\simeq (G_K)_L$ through $G_L$ therefore takes
$(X_l)_L$ to $(X_K)_L$.

For positive $r$, choose the two apartment presentations at $y$ and its
image, and invoke the group hypothesis at depths $r,er$. After the indicated
translations and identification, the upper model's integral points are
Galois stable and their preimage is the lower model's group of integral
points. The order of the Galois group is $e$, prime to the residue
characteristic by tameness. `LiftedLie.reflection` applies
`MaximalUnramified.tameLieLatticeReflection` to these transported models
to compare membership for $Y_L$ and $Y$ for every $Y$ over $K$.
Taking $Y=X_K$ and composing with the two translated membership
equivalences proves the conditional claim for the original $X$.
