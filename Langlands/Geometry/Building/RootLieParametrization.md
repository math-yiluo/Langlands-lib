# The Lie lattice of a parametrized root group

Let \(P\) be parahoric building data satisfying the apartment axioms over
a nonarchimedean local field \(F\). Fix a relative root \(\alpha\) such
that \(2\alpha\) is not a root. Suppose that
\(u:\mathbb G_a\to G\) represents the root subgroup and is equivariant
for the split torus acting with weight \(\alpha\) on the source. Put
\(E=du(\varepsilon)\), where \(\varepsilon\) is the standard tangent
vector of the additive group. For any homomorphism \(u\) from the
additive group, `ParahoricBuildingData.rootLieParametrization` is the
\(F\)-linear map \(s\mapsto s E\) into `GenericLie`. This is the composite
of the linear map with value \(E\) at one and the inverse of
`GenericLie.equiv`. Its construction requires only a valued field and
affineness of the group.

`ParahoricBuildingData.coe_rootLie_eq_parametrization_image` gives the
following description of the root summand in the Lie filtration constructed
by `lieFiltrationData`. For every apartment point \(x\) and nonnegative
real depth \(t\),
\[
   \mathfrak u_{\alpha,x,t}
     = \{s E \mid s\in F,\ u(s)\in U_{\alpha,x,t}\}.
\]
Here the group on the right is `P.filtration x α t`. The formula works
for any inputs of the centralizer model, affine root group model and
minimal congruent order statements. The linear map is injective under
the root hypotheses. In particular `rootLieParametrization_mem_iff`
gives \(sE\in\mathfrak u_{\alpha,x,t}\) if and only if
\(u(s)\in U_{\alpha,x,t}\).

## Proof

The coordinate calculation uses `SplitRootLineValue` and the intrinsic
point-to-Lie equivalence of `RootPointLieNaturality`. For the standard
coordinate of the additive group, `gaPointLie_one` identifies the tangent
of the point of parameter one with `VectorGroup.standardEpsilon` by
checking that their vector Lie coordinates are both one. The linearity
lemma `vectorPointLieEquiv_gaRationalEquiv` then gives \(s\varepsilon\)
for the point of parameter \(s\).

`rootPointLie_intrinsic` computes the intrinsic equivalence using the
chosen representative of the root group in `RootGroupPointLie`, giving
the map `P.rootPointLie` after passage to the ambient Lie algebra.
Compute the same equivalence using \(u\) instead. Torus equivariance
makes the standard additive coordinate a weight coordinate, so
`RelativeRoot.vectorPointLieEquiv_eq_of_weight` permits its use in the
calculation. By linearity of the differential this proves
`rootPointLie_parametrization`, which sends \(u(s)\) to \(s E\).
This composite is injective by `rootPointLie_injOn` and the
equivalence on rational points supplied by representability.

Finally, the exclusion of \(2\alpha\) excludes all higher multiples.
As in `filtration_eq_of_rootLie_eq_of_double_not_mem` in
`KPLieLatticePointSeparation`, the unramified root fiber stabilizer
theorem and `affineRootModelLie_eq_image` identify the affine root Lie
lattices as the images of the corresponding affine root groups.
`coe_rootLie_eq_image` combines these identities at \(x,t\).
Every element of the filtered root group has a scalar parameter because
\(u\) represents the root subgroup. Substitution of the differential
formula in this image gives the asserted equality of sets. Injectivity
then identifies any parameter witnessing membership of \(sE\) with \(s\).
