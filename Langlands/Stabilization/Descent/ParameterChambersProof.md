# Comparing geometric and descent chambers

`Langlands.Stabilization.Descent.PrenormParameters.parameterChambers` proves
`ParameterChambersStatement` for every comparison `C : Comparison M`. The
construction interprets the positive system and conditions (2) and (3) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.1.1, pp. 749–750. Both normalization assertions hold on the full space of
raw pairs.

## The positive indices and their actions

Apply `MW.Local.direction` at the identity to get a regular cocharacter
whose parabolic is the prescribed Borel. The geometric torus and the torus of
the preserved pair have the same image on geometric points. Factoring the
inclusion of the first through the second transports the cocharacter to the
geometric torus and preserves regularity. Its image lies in the centralizer
at the identity, so the twist fixes the transported cocharacter $\nu$.

For a parameter $m$, retain every orbit root index $a$ such that

$$
a.\mathrm{active}(m) \quad\text{and}\quad \langle a.\alpha,\nu\rangle>0.
$$

Activity tests the norm character at $m$ against $-1$ in type 3 and $1$
otherwise. Several absolute indices can give the same restricted root.

Choose a twist-fixed normalizer lift for each Weyl element. Its torus
isomorphism and the induced isomorphism of the norm quotient give a
`MarkedIndex.Frame`. The induced map of indices preserves the type and
transports the norm test. If the lift sends $t$ to $u$, the transformed
character evaluated at $u$ equals the original character evaluated at $t$.
Two lifts differ by a torus point, so this rule holds for every lift.
Evaluation determines a character, and the absolute character determines the
index. Applying the rule to the identity, products and Galois conjugates
therefore proves the Weyl action laws and compatibility with Galois. The
Galois permutations themselves come from the character lattice action.

The Galois translate of $\nu$ is regular and defines the same parabolic.
Indeed, equality can be tested on geometric points, where it follows from
rationality of the Borel. The sign criterion in `regularCocharacterBorel`
and invariance of the lattice pairing now give Galois invariance of the sign
test. The central factor in `M.base` evaluates to one under each norm
character by `parameterRoots`. Thus the Galois action transports the whole
positive set under the prescribed change of origin.

## Transport on a connected centralizer

Fix a representative $q$ of $m$. A twist-fixed map from a split torus into
the geometric torus has image in the twisted centralizer at $q$, since the
torus commutes with $q$. Connectedness puts this image in the neutral
component. This argument applies to $\nu$, its inverse transform by a
normalizer lift, and the fixed torus map from the derived cover.

The lemma `signs` factors the two directions through one maximal torus of
the neutral component. `lift_torus_intersection` supplies the map from the
fixed torus needed by `signedSupport`. The latter identifies the roots on
this maximal torus with the restrictions of the active indices. Pulling
back the two ambient parabolics gives the dynamic parabolics of the
factored directions. By `regularCocharacterBorel`, equality of these
parabolics is equivalent to agreement of the two signs on every active
index. The pairing commutes with restriction, so the comparison can be made
in the original lattice.

For a lift $n$ of $w$, the inverse transform of $\nu$ defines the pullback
of the Borel under $g\mapsto ngn^{-1}$. The sign comparison therefore
expresses `Preserves` on the connected points at $q$. On characters the
same inverse transform computes the character of the moved index. Together
with transport of activity, this gives equality of the transported positive
set with the positive set at $w m$. When $w m$ has a specified representative
$r$, `MW.Frame.lift` gives a lift identifying the two groups. Preservation
is unchanged on replacing the lift, giving precisely `Aligned` in the
transport criterion.

## Left correction and normalization

`Model.central_iff` identifies the subgroup at $m$ with the local Weyl group
at a representative. This group fixes the parameter. A representative of
`M.base σ m` is $(D.z(\sigma))^{-1}(\sigma q)$. Central translation allows
the identity to align it with $\sigma q$, which transports local Weyl group
membership and accounts for the change of origin in normalization.

For a map from $w^{-1}m$ to $m$, `Geometry.correct` gives an aligned $v$
with $vw^{-1}$ in the local Weyl group at the target. Thus $a=vw^{-1}$ is
a left correction. The transport criterion and `Aligned.unique_coset`
give uniqueness. This constructs `Chambers.adjust`.

Finally `C.mu`, `C.omega` and the fixed-point equation of the descent pair
turn `Normalized` into the alignment criterion of `MW.Raw.positive_iff`.
By `C.cosets`, the corrected pair has the same parameter and left cosets
as the original pair. The forward implication for `normalize` follows from
`Chambers.correct_mem` and `Chambers.normalize_normalized`. Conversely,
`Chambers.Normalized.eq_normalize` identifies any positive pair in those
cosets with the normalized pair.
