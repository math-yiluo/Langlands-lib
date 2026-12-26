# The toral constant of a normalization depends only on the Cartan

Module `Langlands.Endoscopy.LieKernel.WeylDensity`.

Let `F` be a nonarchimedean local field of characteristic zero and `G` an affine group scheme
over `F`, locally of finite type, with rational Lie algebra `𝔤 = Space G`. For kernel data
`P : Kernel G ψ`, the Cartan `Cartan G x` of a point carries the self-dual measure `P.dZ x` of the
restricted invariant pairing, and the torus `torus G x` (the stabilizer of `x` in `G(F)`)
carries the Haar measure `(P.measures x hx).dh`. A normalization `N : P.Normalization` records,
for each regular `x`, a constant `N.b x > 0` such that `N.b x • P.dZ x` corresponds to the
torus measure through the exponential graph near `0` (`CartanExponential`, field
`Normalization.toral`). This module shows that `N.b x` depends only on the Cartan of `x` when the
torus measures are coherent (`CoherentMeasures`). In the Weyl integration formula
(`Kernel.WeylIntegration`) the factor `N.b Z / N.a` is integrated over each Cartan
`Cartan G x`; by this result `N.b Z = N.b x` at every regular `Z` with
`Cartan G Z = Cartan G x`.

## Statements

- `eq_of_exponential`: let `D` assign a measure to every subspace of `𝔤`, let `S₁ = S₂` be
  subspaces and `T₁ = T₂` subgroups of `G(F)` with `T₁` measurable, and suppose `D S₁` is a
  Haar measure. Let `μ₁`, `μ₂` be measures on `T₁`, `T₂` with the same image in `G(F)`, and
  `b₁, b₂ > 0`. If each `bᵢ • D Sᵢ` agrees with `μᵢ` on the exponential images of all open
  `W ∋ 0` inside some open `Uᵢ ∋ 0`, that is,
  `bᵢ · D Sᵢ (W) = μᵢ {t | t = exp V for some V ∈ W}`, then `b₁ = b₂`.
- `isAddHaarMeasure_dZ`: for regular `x`, `P.dZ x` is a Haar measure.
- `b_eq_of_cartan_eq`: if the torus measures of `P` are coherent, then for regular `x`, `z`
  with `Cartan G z = Cartan G x`, `N.b z = N.b x` for every normalization `N`.

## Proofs

`eq_of_exponential`. The subspaces and the subgroups are given twice, with equalities, so that
the Cartans and tori of two different points, which are different types in Lean, can be
identified: after substituting the equalities there is one subspace `S` and one subgroup `T`.
Since `T` is measurable, the inclusion `T → G(F)` is a measurable embedding, so the push-forward
along it is injective and `μ₁ = μ₂`. By `CartanExponentialProof.exists_small` there is an open
`W ∋ 0` inside both neighbourhoods `U₁`, `U₂` whose `D S`-measure is nonzero and finite. Both
comparisons at `W` give `b₁ · D S (W) = b₂ · D S (W)`, hence `b₁ = b₂` (both are positive).

`isAddHaarMeasure_dZ`. The pairing restricted to `Cartan G x` is symmetric
(`WeylSplit.isSymm_restrict`). It is nondegenerate (`WeylSplit.nondegenerate_restrict`) because
`Cartan G x` and the range of `ad x` are complementary (`WeylCartanFacts.isCompl_cartan_range`)
and orthogonal (`WeylCartanFacts.form_cartan_bracket`). So the character `ψ` of the restricted
pairing is a self-dual bicharacter
(`HarmonicAnalysis.UnitConjugation.isSelfDualBicharacter_pairingCharacter`), and its self-dual
measure is a Haar measure (`HarmonicAnalysis.isAddHaarMeasure_selfDualMeasure`).

`b_eq_of_cartan_eq`. Regular points with the same Cartan have the same torus
(`WeylCartanFacts.cartan_eq_iff_torus_eq`), so the identity element conjugates the torus of `x`
onto the torus of `z`, and coherence gives the same image in `G(F)` for the two torus measures.
The torus of `z` is closed (`OrbitMeasure.closed`), hence measurable. The measure `P.dZ y` is
the self-dual measure of the pairing restricted to `Cartan G y`, a function of the subspace
alone. So `eq_of_exponential` applies with `D S` the self-dual measure of the pairing
restricted to `S`, using the comparisons `N.toral z hz` and `N.toral x hx`, the positivity
`N.toralPositive`, and `isAddHaarMeasure_dZ`.
