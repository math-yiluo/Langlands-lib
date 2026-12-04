# Restricting relative covered induction to determinant powers

Let `F` be a nonarchimedean local field, `n` a natural number with `(n : F) ≠ 0`
(hypothesis `hn`), `σ` a central 2-cocycle on `GL_r(F)` with values in the `n`-th
roots of unity, and `D` local splitting data for its cover; the cover carries the
topology `D.topology`, and all subgroups below have the subspace topology. Let
`I ⊆ K` be sets of simple roots, so that
the covered standard Levi `kpStandardLevi σ I` is contained in `kpStandardLevi σ K`
and its block shape refines that of `K`. This module restricts normalized
induction `kpLeviInduction σ D hn hIK` from the covered Levi of `I` to the covered
Levi of `K` to the open subgroup of `kpStandardLevi σ K` whose blocks have
determinant an `n`-th power.

## Declarations

- `kpStandardLeviPowerOpenSubgroup σ D hn K` is the covered blockwise
  determinant-power subgroup `coveredLeviPowerOpenSubgroup (kpRootShape r K) n σ hn D`
  of the Library, regarded as an open subgroup of `kpStandardLevi σ K`. Openness
  comes from the Library's `determinantPowerOpenSubgroup`, which needs
  `(n : F) ≠ 0`. The two subgroups of the cover are equal by definition; the
  separate declaration gives it the topology of `kpStandardLevi σ K` for
  instance search.
- `kpStandardParabolic_factor_blockPower`: every element of `kpStandardLevi σ K`
  is `p * y` with `p` in the covered parabolic `kpStandardParabolic σ I` intersected
  with `kpStandardLevi σ K`, and `y` in the open power subgroup. The refinement of
  the block shape of `K` to that of `I` comes from
  `Aubert.exists_refinement_of_cuts_subset`, and
  `leviPreimage_factor_refined_power` supplies a factor `p` in the covered fine
  Levi, which lies in the covered parabolic by
  `kpStandard_isSemidirectDecomposition`.
- `kpLeviInductionPowerEquiv σ D hn hIK A`: for a smooth representation `A` of
  `kpStandardLevi σ I`, the restriction of `(kpLeviInduction σ D hn hIK).obj A` to
  the open power subgroup is equivalent to smooth induction, from the intersection
  of the relative covered parabolic with the open power subgroup, of the
  restriction of the normalized inducing action (`inducingRepresentation`,
  including its half-modulus twist). The normalized induction is by definition
  smooth induction of the inducing action
  (`normalizedInductionFunctor_obj_representation`), and the factorization above
  is the hypothesis of the Library's `Induction.openSubgroupInductionEquiv`:
  restriction to the open subgroup, inverted by extension through covariance.

In Kaplan, Lapid, and Zou, the proof of Proposition 5.1 (p. 1068) compares
parabolic induction on covered Levis with induction on their determinant-power
subgroups `H_{γ,β}` of Section 4.2 through restriction functors and transitivity
of induction. The equivalence above is the restriction of relative parabolic
induction from a covered Levi to its blockwise power subgroup when the two meet
in a single double coset. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
