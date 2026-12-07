# Whittaker functionals on the image of an intertwiner

This file reduces the dimension of the Whittaker functionals on the image of an
intertwiner between principal series of the Kazhdan–Patterson cover of
\(\mathrm{GL}_{r+1}\) to the rank of a linear map between the duals of the finite
dimensional inducing spaces.

## Precomposition

For a subgroup \(U\) of a group \(G\), a character \(\theta\) of \(U\) and an
intertwiner \(f\colon\rho\to\sigma\), the Library's
`Langlands.Whittaker.functionalsComap f` (module
`Langlands.Representation.Whittaker.Transport`) sends a
\((U,\theta)\)-Whittaker functional \(\mu\) on \(\sigma\) to \(\mu\circ f\). It is
injective when \(f\) is surjective (`Langlands.Whittaker.functionalsComap_injective`,
module `Langlands.Representation.Whittaker.FunctionalExactness`) and reverses
composition (`functionalsComap_comp`, proved here).

`Langlands.Whittaker.functionalsComap_surjective_of_smooth`, of the same module, proves
that it is surjective when \(f\) is injective, \(\sigma\) is smooth, \(U\) is a union of
compact subgroups (`IsLimitOfCompactSubgroups`) and \(\theta\) is locally constant. The
map induced by \(f\) on \((U,\theta)\)-twisted coinvariants is then injective, and a
Whittaker functional on \(\rho\), which is a linear form on the coinvariants of
\(\rho\), composed with a left inverse of the induced map gives a Whittaker functional
on \(\sigma\) restricting to it.

## The image of an intertwiner

For an intertwiner \(I\) from \(\rho\) to a smooth representation \(A\),
`intertwinerCorestrict I` is \(I\) with codomain the subrepresentation
`A.subrepresentation I.range`; it is surjective, and composing it with the
inclusion gives back \(I\). Under the hypotheses above on \(U\) and \(\theta\),
`rank_whittaker_intertwinerImage` states that the Whittaker functionals on the
image have the rank of the range of `functionalsComap I`. Restriction from
\(A\) to the image is surjective by `functionalsComap_surjective_of_smooth`, so the range
of precomposition with \(I\) is that of precomposition with the corestriction,
which is injective.

## Jacquet functionals of principal series

`isLimitOfCompactSubgroups_kpWhittakerSubgroup` and
`kpWhittakerCharacter_isLocallyConstant` supply the hypotheses on the lifted upper
unipotent group and the Whittaker character of \(\psi\).

For an inducing datum \(P\) and a measure \(\mu\) on the lifted upper unipotent
group that is right invariant and finite on compact sets,
`kpWhittakerJacquetMap hn P ψ μ` is the linear map
\(\ell\mapsto\Lambda^P_\ell\) from the dual of the inducing space
`P.torusRepresentation` to the Whittaker functionals on the principal series, with
\(\Lambda^P_\ell\) the Jacquet functional
`openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation) μ ℓ`.
If \(\mu\) is also positive on open sets the map is injective
(`kpWhittakerJacquetMap_injective`, from `openOrbitJacquetFunctional_injective`).
If moreover the inducing space is finite dimensional it is surjective
(`kpWhittakerJacquetMap_surjective`, from `exists_openOrbitJacquetFunctional_eq`),
and `kpWhittakerJacquetEquiv` is the resulting linear equivalence.

## The transpose

Fix such a measure \(\mu\) that is positive on open sets. For an intertwiner \(I\)
from the principal series of \(P\) to that of \(Q\), with the inducing space of
\(P\) finite dimensional, `kpWhittakerTranspose hn ψ I μ` is
the linear map \(I^\sharp\) from the dual of the inducing space of \(Q\) to that of
\(P\) given by \(\Lambda^P_{I^\sharp\ell}=\Lambda^Q_\ell\circ I\)
(`openOrbitJacquetFunctional_kpWhittakerTranspose`). It is
\((\Lambda^P)^{-1}\circ(\text{precomposition with }I)\circ\Lambda^Q\), and it is the
only map with this property (`kpWhittakerTranspose_eq_of_forall`). The transpose of
a composition of intertwiners is the composition of the transposes in the reverse
order (`kpWhittakerTranspose_comp`).

`rank_kpWhittakerFunctionals_intertwinerImage` states that, when both inducing
spaces are finite dimensional, the Whittaker functionals on the image
`kpPrincipalSeriesIntertwinerImage hn I` form a space whose rank is that of the
range of \(I^\sharp\). It combines `rank_whittaker_intertwinerImage` with the
surjectivity of \(\Lambda^Q\) and the bijectivity of \(\Lambda^P\)
(`rank_range_symm_comp_comp`).

## Provenance

Kazhdan and Patterson, *Metaplectic forms* (1984), §I.3, printed pp. 76–77, regard
a Whittaker functional on the exceptional representation \(V_0(\omega')\), the
image of the intertwining operator, as a Whittaker functional on the principal
series that vanishes on its kernel, and express it in the basis \(\lambda_\eta\);
the coefficients of the intertwining operators in this basis are their
\(\tau(w,\omega',\eta,\eta')\). Here a basis is replaced by the identification of
Whittaker functionals with the dual of the inducing space through Jacquet
functionals, and the extension of functionals from the image to the target
replaces their description of the image as a quotient.
