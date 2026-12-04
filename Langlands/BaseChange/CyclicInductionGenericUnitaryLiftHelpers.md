# Auxiliary results for `κ`-lifts of generic unitary representations

The module `Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers`
collects the elementary facts that the deductions of
`CyclicInductionGenericUnitaryLiftStatement` and of
`CyclicInductionGenericUnitaryNonvanishingLiftStatement` from the lift of
discrete series use
(`Langlands/BaseChange/CyclicInductionGenericUnitaryLiftReduction.lean` and
`Langlands/BaseChange/CyclicInductionGenericUnitaryNonvanishingLiftReduction.lean`).

## Fields and transfer data

- `charZero_of_algebra`: an extension of a field of characteristic zero has
  characteristic zero.
- `exists_ne_zero_neg_eigenvector`: if `IsCyclicAlgebra σ₀ d` holds for a
  field `E` and `d` is even, some `x ≠ 0` has `σ₀ x = -x`. The distinct powers
  `σ₀^i`, `i < d`, are linearly independent characters of `E` with values in
  `E` (Dedekind, `linearIndependent_monoidHom`), so
  `T = Σ_{i<d} (-1)^i σ₀^i` is not zero; since `σ₀^d = 1` and `d` is even,
  `σ₀(T y) = -T y` for every `y`.
- `exists_ne_zero_sign_eigenvector`: for every `n` there is `x ≠ 0` with
  `σ₀ x = (-1)^{n(d-1)} x`; for odd `n(d-1)` the degree `d` is even. These are
  the conditions on the elements that define the transfer factors in
  `CyclicInductionDiscreteSeriesLiftStatement` (Henniart–Herb, Lemma 3.2).
- `exists_unit_mul_prod_eq`: if `e₀` and the `e_a` satisfy these conditions
  for `m` and for the blocks `m_a` of a block shape of `m`, then
  `e₀ = h ∏ e_a` with `h ∈ Fˣ`: the quotient is fixed by `σ₀`, since
  `Σ m_a = m`, hence lies in `F` by the last clause of `IsCyclicAlgebra`.
  This is the element `h` of Henniart–Lemaire (2010), 3.6.

## Reindexing and equivalences

- `reindex_finCongr_reindex_finCongr`: two reindexings of `GL_n` along
  `finCongr` of equalities of ranks compose to the reindexing along the
  composite equality (after substituting the equalities, both sides are the
  identity by `RankinSelberg.reindex_finCongr_self`).
- `Langlands.Classification.QuotientHom.equivOfApplyEq`: two representations on the same space with the same
  operators are equivalent. With `Cohomology.HyperextAbutment.equivComp`
  (an equivalence remains one after composing both representations with a
  group homomorphism) it gives the equivalences below.
- `RankEquivalent n η a b`: for a family `η_a` of representations of
  `GL_{n_a}(K)`, `n_a = n_b` and `η_b`, transported to `GL_{n_a}(K)` along
  this equality, is isomorphic to `η_a`. It is reflexive, symmetric and
  transitive (`rankEquivalent_refl`, `rankEquivalent_symm`,
  `rankEquivalent_trans`).
- `nonempty_equiv_comp_reindex_of_eq`: two transports of the same
  representation `π_r` to groups of equal rank are isomorphic after the
  comparison of the ranks.

## `κ`-lifts

- `isKappaLift_of_equiv_left`: if `π` is a `κ`-lift of `τ` and `τ'` is
  isomorphic to `τ`, then `π` is a `κ`-lift of `τ'` with the same operator and
  constant, because isomorphic admissible representations have the same
  distribution character (`Character.distribution_eq_of_equivariant`). The two
  spaces may lie in different universes.
- `isKappaLift_comp_reindex`: a `κ`-lift is transported along an equality of
  ranks `n = n'`, reindexing `GL_{n'}(E)` and `GL_{n'd}(F)`, when the element
  defining the transfer factor is a function of the rank.

## Galois conjugation

- `entrywiseAutContinuous σ n`: the entrywise action of an `F`-automorphism
  of `E` on `GL_n(E)`, as an automorphism of topological groups.
- `determinantNorm_entrywiseAut_eq`: `|det(g^σ)|_E = |det g|_E`, since the
  normalized absolute value of `E` is invariant under continuous automorphisms
  (`normalizedAbsUnits_algEquiv`, with `TwistedLocalDescent.normalizedAbs_ofInstances`).
- `realPowerTwist_comp_entrywiseAut`: the Galois conjugate of `ν^s η` is
  `ν^s` times the Galois conjugate of `η`.
- `isSquareIntegrable_comp_continuousMulEquiv_of`: square-integrability
  (`JacquetLanglands.IsSquareIntegrable`) is preserved by composition with a
  topological group automorphism, from
  `isSquareIntegrableModCenter_comp_continuousMulEquiv` and the image of Haar
  measures on the central quotient.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, 3.2–3.3,
  printed pp. 139–140. `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84, 2.3, printed p. 46,
  and 3.6, printed p. 57.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
