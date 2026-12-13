# The identity Weyl element acts by the identity

`Langlands.BaseChange.Unitary.PrincipalSeries.unramifiedUniformSelfIntertwinerOne`
proves [UnramifiedUniformSelfIntertwinerOne](UnramifiedUniformSelfIntertwinerOne.md).
For the rational Borel and root models, every equivariant endomorphism of the
principal series satisfying [uniform normalization](UnramifiedUniformNormalization.md)
at the identity Weyl element equals `Representation.IntertwiningMap.id`.

## Source and scope

C. David Keys, *Reducibility of unramified unitary principal series and class-1
representations*, Math. Ann. 260 (1982), §2, printed p. 398, gives the
intertwining integral and normalization and states the homomorphism property
on the stabilizer in the unitary setting. Its value at the identity is thus the
identity operator. The proof here evaluates the integral directly. It applies
to any unramified character for which the specified endomorphism satisfies
uniform normalization. It makes no existence or continuation assertion.

The source is `keys-1982-reducibility-unramified-unitary-principal-series`,
SHA-256 `f0d598d7b84295069c7c360c4fcf6142deacb0b53a6f8e8988f54356827fbb26`.

## Proof

Choose a generic cocharacter \(\lambda\) of the split torus presenting the
Borel as \(P(\lambda)\) by `RationalRootModel.exists_borelCocharacter`.
Each indexed positive root pairs strictly positively with \(\lambda\) by
`mem_borelSplitRoots_iff` and `positiveRoots_mem`. Evaluating an alleged
inversion by the identity on the corresponding lattice vector would equate
a positive integer with a negative integer. Thus `inversions_one` gives the
empty inversion set and the product defining `RootData.c` equals one.

Every root of the specified opposite Borel pairs positively with
\(-\lambda\) by `oppositeRoots`. Applied inside this smooth connected affine
Borel, `Dynamic.parabolic_eq_top_of_nonnegative_relativeRoots` shows that
its parabolic for \(-\lambda\) is the whole Borel. Functoriality and the
agreement of the two torus inclusions consequently place its image in the
ambient \(P(-\lambda)\). The two ambient dynamic parabolics intersect in the
centralizer of \(\lambda\). By `genericCentralizer` and
`torusCentralizer_splitInclusion` this is the given maximal torus.
Taking rational points and transporting by the model's point isomorphism
places every element common to the two radicals in `B.borel.M`. Its
intersection with `B.borel.U` is trivial, proving `eq_one_of_mem_radicals`.

For each vector \(f\), the first clause of uniform normalization supplies a
radial direction and a family \(f_s\) agreeing with \(f\) on the level \(K\).
Apply the second clause to that family and the representative \(n=1\in K\).
The integration subgroup is precisely the intersection just computed.
Its restricted level is the whole subgroup, of Haar mass one by
`Measure.haarMeasure_self`. Every integrand is constant there, so
`integral_trivial_radical` evaluates the integral at the identity. At each
\(\kappa\in K\) the normalized integral is therefore the constant
\(f_s(\kappa)=f(\kappa)\). Uniqueness of the right-hand limit at zero gives
\((Af)(\kappa)=f(\kappa)\). Finally `principalSeries_eq_of_eval_level` with
`unramifiedBorelIwasawaDecomposition` gives \(Af=f\) on the entire group,
and extensionality gives the operator equality.
