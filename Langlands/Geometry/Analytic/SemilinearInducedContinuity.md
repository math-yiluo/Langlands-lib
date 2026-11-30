# Affinoid function tests for the semilinear action on an induced space

## Setting

`K` is a complete ultrametric field in universe `u`, `G` is a group in
universe `z`, and `H` is a subgroup of `G`. `X` is an object of
`K.CompatibleAnalyticCategory.{u, max z v}`, the localized category of
compatible affinoid atlas presentations over `K`; the universe
`max z v` admits the disjoint union indexed by `G ⧸ H`.
`χ : G →* Aut (op K)` is a specified action of `G` on the opposite
field object, and `ρ : H →* Aut (withField K X)` is an action of `H` on
`X` by automorphisms of `SpaceOverField`, the category of analytic
spaces over varying fields. The hypothesis `hχ` says that the field
component `fieldProjection.map (ρ h).asIso.hom` of `ρ h` is `χ h` for
every `h : H`. No Hausdorff or compactness assumption is made on `X`.

The following objects are defined in `SemilinearInducedSpace`. For a
coset `c` with chosen representative `c.out`, `twistedCopies H X χ c`
is the scalar extension of `X` along the field isomorphism underlying
`χ c.out⁻¹`, and `twist H X χ c` is the isomorphism from
`withField K X` to that copy. `space H X χ` is the disjoint union of
the copies over `G ⧸ H`, with coprojections `copy H X χ c`, and
`inducedAction H X χ ρ hχ` is the action of `G` on it: for `g : G` and
a coset `c`, with `correction H g c` the element `h` of `H` such that
`g * c.out = (g • c).out * h`, the operator of `g` restricted to the
copy of `c` is the inverse twist of `c`, followed by `ρ h`, the twist
of `g • c` and the coprojection of `g • c`.

`IsContinuousSemilinearAction`, defined in
`SemilinearAnalyticContinuity` for a homomorphism from a group with a
topology to the automorphism group of an object of `SpaceOverField`,
says that every function test `U.IsNearIdentity (σ g) s ε` with
`ε > 0`, on an affinoid probe `U` of the object and an element `s` of
the algebra of its greatest chart, holds for `g` in a neighbourhood of
`1`.

## Declarations

The module has one public declaration.

`isContinuousSemilinearAction_inducedAction` assumes that `G` is a
topological group, that `H` is open in `G` (`hH`), and that
`IsContinuousSemilinearAction ρ` holds for the subspace topology on
`H` (`hρ`). It proves
`IsContinuousSemilinearAction (inducedAction H X χ ρ hχ).ρAut`.

The proof takes a probe `U` of `space H X χ`, an element `s` of its
algebra and `ε > 0`, and proceeds as follows.

1. `fixedFieldUnionProbeCover` of `GroundFieldDisjointUnionProbeCover`
   gives a finite `Cover` of `U` by probes of the union, each with a
   `UnionProbePiece`: a coset `c`, a probe `P` of the copy of `c`, and
   an isomorphism of probe sources commuting with the arrows to the
   union. By `Cover.eventually_isNearIdentity` of
   `SemilinearAffinoidProbeCover` it suffices to prove, for each member
   `W` of the cover, the eventual test for the restriction of `s` to
   `W`.
2. `inverseScalarExtensionProbe` of
   `SemilinearAffinoidProbeInverseExtension`, for the field isomorphism
   underlying `χ c.out⁻¹`, turns `P` into a probe `V` of
   `withField K X`, with an isomorphism between the sources of `V` and
   `P`. Composing gives an isomorphism `i` from the source of `W` to
   the source of `V` such that `i`, followed by the arrow of `V`, the
   twist of `c` and the coprojection of `c`, is the arrow of `W`.
3. Let `t` be the element of the algebra of `V` obtained from the
   restricted section by `fieldChangingPullback` along the inverse of
   `i`. The hypothesis `hρ` gives the test of `ρ h` on `(V, t, ε)` for
   `h` near `1` in `H`. By `eventually_cosetCorrection` of
   `SemilinearInducedPoints`, which uses that `H` is open, for `g` near
   `1` in `G` one has `g • c = c` and the test holds for
   `h = correction H g c`.
4. For such `g`, the twist of `c` followed by the coprojection of `c`
   intertwines `ρ (correction H g c)` with the operator of `g` on the
   union. `isNearIdentity_of_intertwiningIso` of
   `SemilinearAffinoidProbeTest` transports the test from `V` to `W`.

## Scope

The module does not prove that the induced space is Hausdorff or that
the induced action is jointly continuous on points; those statements
are `t2Space_inducedPoints` and `continuous_actionMap_points` of
`SemilinearInducedPoints`. It does not prove a converse, that
continuity of the induced action implies continuity of `ρ`. It does
not treat a subgroup that is not open. The continuity condition is the
probe condition of the Library throughout; the module does not compare
it with continuity of the homomorphism to the automorphism group for
the topology defined by compact analytic domains.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), Construction 1.1.2, p. 2 (PDF p. 2),
takes an open subgroup `H` of a topological group `G` and an `H`-space
`X`, that is, an analytic space with a continuous action of `H`, and
asserts that the disjoint union of copies of `X` indexed by `G/H`,
with the action given by the coset formula, is a `G`-space. The
construction gives the formula for the action and the universal
property; it contains no argument for the continuity of the action on
the union. In §1.1, pp. 1–2, that manuscript assumes all analytic
spaces Hausdorff and calls an action continuous when the homomorphism
to the automorphism group is continuous for the topology defined by
the subgroups of automorphisms `σ` with `σ(U_i) = U_i` and
`ρ(σ_i^* f_ij − f_ij) ≤ t_ij`, for finite families of compact analytic
domains `U_i`, analytic functions `f_ij` on them and positive numbers
`t_ij`. The same topology is defined in V. G. Berkovich, *Vanishing
cycles for formal schemes*, Invent. Math. 115 (1994), §6, printed
pp. 557–558 (PDF pp. 19–20), which also assumes all analytic spaces
Hausdorff and remarks, before Proposition 6.1 on printed p. 558, that
for each such datum `ε` there is a datum `δ ≤ ε` that is the infimum
of data defined by triples of an affinoid domain, an analytic function
on it and a positive number.

The theorem of this module is the continuity assertion of the
construction for the probe condition of the Library, with the copies
twisted by the specified action `χ` on the ground field as in
`SemilinearInducedSpace`; the manuscript does not specify such an
action. The Hausdorff hypothesis of the two sources is not used. The
proof is derived from the cover of a probe of a disjoint union by
probes of components, the inverse scalar extension of probes and the
transport of function tests in the Library. The manuscript is the
literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
