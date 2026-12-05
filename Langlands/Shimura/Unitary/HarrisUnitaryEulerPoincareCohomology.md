# Nonzero cohomology from a nonzero Euler–Poincaré trace

Module `Langlands.Shimura.Unitary.HarrisUnitaryEulerPoincareCohomology`. Its first part lies in
the namespace `Langlands.Shimura.ClozelRealPlace` of `HarrisClozelRealPlaceInputs`, its second
in `Langlands.Shimura`. It builds on `HarrisUnitaryCoefficientVectors` (and through it on
`HarrisUnitaryCoefficientFactor`, `HarrisUnitaryCoefficientCohomology`,
`HarrisUnitaryFactorTensorCohomology` and `HarrisUnitaryFactorCohomology`) and on
`HarrisClozelRealPlaceInputs`.

Let `σ = harrisArchimedeanInvolution n I d`. Its unitary group `σ.unitary` is the real unitary
group of Harris's signature, and `HarrisUnitaryLieAlgebra n I = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` is the
complexification of its Lie algebra. The pair `harrisUnitaryPair n I d` has this Lie algebra
and the compact group `K₀,∞ = harrisUnitaryK n I d`. The pair `harrisUnitaryPair n Unit ()`
belongs to the factor at the distinguished index `d` alone, with compact group
`K₁ = harrisUnitaryK n Unit ()`; its real group is the unitary group of
`noncompactInvolution n = harrisArchimedeanInvolution n Unit ()`. The factors away from `d`
form the compact group `K' = harrisFactorComplement n d`.

For a `(𝔤, K₀,∞)`-module `V` and a finite-dimensional coefficient system `W` with irreducible
differential, `HarrisUnitaryCoefficientVectors` proves
\[
H^q\Big(\prod_{i\in I}\mathfrak{gl}_n(\mathbb C), K_{0,\infty}; V \otimes W\Big) \;\cong\;
H^q\big(\mathfrak{gl}_n(\mathbb C), K_1; \operatorname{Hom}_{K'}(M^*, V) \otimes S\big),
\]
where `M` is an irreducible representation of `K'` inside `W` and `S = Hom_{K'}(M, W)` is its
multiplicity space, a coefficient system of the factor at `d`. This module draws the consequence
used at the real places in the proof of Clozel's Proposition 4.11(ii): if
`Hom_{K'}(M^*, V)` is the module of `K₁`-finite vectors of a unitary irreducible representation
`P` of the factor at `d`, and `tr P(f) ≠ 0` for a function `f` whose traces are a fixed nonzero
multiple of the Euler–Poincaré characteristics with coefficients in `S`, then
`H^i(𝔤, K₀,∞; V ⊗ W) ≠ 0` for some `i ≤ 2(n - 1)`.

Matrix sizes. The definitions and theorems of this module hold for every `n : ℕ`, as do those
of the modules it builds on. For `n ≥ 1` the real group is `U(n - 1, 1) × ∏_{i ≠ d} U(n)`, the
factor at `d` is `U(n - 1, 1)` and `K₁ = harrisUnitaryK n Unit () = U(n - 1) × U(1)`. The
factor at `d` is noncompact for `n ≥ 2`. For `n = 1` it is `U(0, 1) ≅ U(1)`, which is compact.
At `n = 0` the matrix rings on `Fin 0` have one element, so all the groups are trivial and the
Lie algebras are zero (the convention of `HarrisUnitaryArchimedeanPair.md`). The names
`U(n - 1, 1)` and `U(n - 1) × U(1)` refer to `n ≥ 1`. The factors away from `d` are the groups
`U(n)` for every `n`. Their product `K'` is compact, and it is trivial when `n = 0` or
`I = {d}`. The pair of `NoncompactPlacePair` is asserted for `n ≥ 1` only, and the theorems
that use it carry the hypothesis `1 ≤ n`.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
  - Corollaire 3.11, printed p. 118: for the function `f` of Lemme 3.10 and every admissible
    representation `p` of finite length of `U(R)`,
    `trace p(f) = ((-1)^{pq} / N) · ep(𝔲, K; p ⊗ ξ)`, where `N` is the size of the
    discrete-series packet and `pq = n - 1` for `U(n - 1, 1)`. `NoncompactPlacePair` states this for unitary irreducible `p` of
    `U(n - 1, 1)`, with the Euler–Poincaré characteristic in the degrees `0, …, 2(n - 1)`.
  - Proposition 4.11(ii), printed p. 129, with its proof ending on printed p. 130: the
    automorphic representation `T` has nonzero `(𝔤, K)`-cohomology with coefficients at every
    real place. The proof finds `T` with `trace T_S(f_S) ≠ 0` and concludes (ii) at the real
    places "puisque f est une fonction d'Euler-Poincaré"; a nonzero Euler–Poincaré
    characteristic forces a nonzero cohomology group.

The deductions of this module are elementary and self-contained, given the modules named above.
The trace identity itself is the hypothesis `NoncompactPlacePair` of `HarrisClozelRealPlaceInputs`;
this module does not prove it.

## Traces and Euler–Poincaré characteristics

In the namespace `Langlands.Shimura.ClozelRealPlace`:

- `HasTrace.unique`: `HasTrace action μ f B t` and `HasTrace action μ f B t'` imply `t = t'`.
  Both operators are given vectorwise by the same integrals `∫ f(g) action(g)(B x) dμ(g)`, so
  they are equal, and so are their traces.
- `NoncompactRepresentation.eulerPoincare_ne_zero_of_hasTrace`: if
  `HasTrace P.action μU f 1 (c * P.eulerPoincare ξK ξ)` and `HasTrace P.action μU f 1 t` with
  `t ≠ 0`, then `P.eulerPoincare ξK ξ ≠ 0`. By uniqueness `t = c · EP(P ⊗ ξ)`.
- `NoncompactRepresentation.exists_nontrivial_of_eulerPoincare_ne_zero`: if
  `EP(P ⊗ ξ) = ∑_{i ≤ 2(n - 1)} (-1)^i dim H^i(𝔤𝔩_n(ℂ), K₁; P_K ⊗ ξ) ≠ 0`, where `P_K` is the
  module `(noncompactFinite n P.action).toRepresentation`, `P.lie` of `K₁`-finite vectors,
  then `harrisUnitaryTensorCohomology (noncompactFinite n P.action).toRepresentation P.lie ξK ξ i`
  is nontrivial for some `i ≤ 2(n - 1)`. This is `exists_nontrivial_cohomology_of_sum_ne_zero`
  of `HarrisUnitaryFactorCohomology`: a sum with all terms zero is zero. The dimension is
  Mathlib's `Module.finrank`, which is `0` for a space of infinite dimension; the implication
  needs no finiteness of the cohomology.

## The pair at a place of signature `(n - 1, 1)`

- `IsNoncompactPlaceTestPair κ ξK ξ μG μU φ f` is the conjunction of the eight properties that
  `NoncompactPlacePair` asserts of its pair `(φ, f)`: `φ` is a smooth compactly supported
  function on `GL_n(ℂ)` (`IsTestFunction`), finite on both sides under `U(n)` (`IsBiFinite`);
  `f` is a smooth compactly supported function on the unitary group of `noncompactInvolution n`,
  finite on both sides under `K₁`; for every unitary irreducible representation `Π` of
  `GL_n(ℂ)` and every nonzero intertwiner `A` of `Π` with `Π ∘ θ`, the twisted trace
  `tr(Π(φ) A)` is nonzero if `Π` has the infinitesimal character of highest weight
  `baseChangeWeight κ = (-w₀κ, κ)` and zero otherwise (`HasTwistedTracesOfWeight`); there is `c ≠ 0` with
  `HasTrace P.action μU f 1 (c * P.eulerPoincare ξK ξ)` for every
  `P : NoncompactRepresentation n`; `φ` and `f` are associated (`IsAssociated`); and the twisted
  orbital integrals of `φ` satisfy `HasEllipticTwistedOrbitalIntegrals`.
- `NoncompactPlacePair.exists_testPair`: given `NoncompactPlacePair n`, `1 ≤ n`, a strictly
  decreasing `κ`, a finite-dimensional `(ξK, ξ)` with `ξ` irreducible of highest weight `κ` and
  differential of `ξK` (`IsHarrisUnitaryDifferential`), and Haar measures `μG`, `μU`, there is
  a pair `(φ, f)` with `IsNoncompactPlaceTestPair κ ξK ξ μG μU φ f`.
- `IsNoncompactPlaceTestPair.exists_nontrivial_of_hasTrace`: for such a pair, every
  `P : NoncompactRepresentation n` with `HasTrace P.action μU f 1 t` and `t ≠ 0` has
  `H^i(𝔤𝔩_n(ℂ), K₁; P_K ⊗ ξ) ≠ 0` for some `i ≤ 2(n - 1)`.

## The product of the real factors

In the namespace `Langlands.Shimura`. Let `(ρ, π)` be a module of `harrisUnitaryPair n I d` on
`V` with `hGK : (harrisUnitaryPair n I d).IsGKModule ρ π`, let `(ξK, ξ)` be a coefficient system
of `σ.unitary` on a finite-dimensional `W` with `hξ : IsHarrisUnitaryDifferential ξK ξ` and
`hirr : IsIrreducibleLieRepresentation ξ`, and let `M` be a subrepresentation of the restriction
of `ξK` to `K'` (`harrisFactorComplementRep ξK`) with `hM : IsAtom M`. The multiplicity space
`S = harrisFactorMultiplicity M` carries the actions `harrisFactorMultiplicityK M` of the factor
at `d` and `harrisFactorMultiplicityLie M hξ` of `𝔤𝔩_n(ℂ)` (`HarrisUnitaryCoefficientFactor`).

- `NoncompactPlacePair.exists_testPair_harrisFactorMultiplicity`: given
  `NoncompactPlacePair n`, `1 ≤ n`, a highest weight `κ : I → Fin n → ℤ` of `ξ`
  (`IsHarrisUnitaryHighestWeight ξ κ`) with `κ d` strictly decreasing, and Haar measures `μG`,
  `μU`, there is a pair `(φ, f)` with
  `IsNoncompactPlaceTestPair (κ d) (harrisFactorMultiplicityK M) (harrisFactorMultiplicityLie M hξ) μG μU φ f`.
  The hypotheses of `NoncompactPlacePair` for `S` are `harrisFactorMultiplicity_isIrreducible`,
  `harrisFactorMultiplicity_highestWeight` (highest weight `κ d`),
  `isHarrisUnitaryDifferential_harrisFactorMultiplicity` and the finite dimension of `S`.
- `exists_nontrivial_harrisUnitaryTensorCohomology_of_eulerPoincare`: let
  `P : NoncompactRepresentation n` and let `e` be a coefficient intertwiner of the one-factor pair
  from `P_K` to `Hom_{K'}(M^*, V)` with its actions `harrisCoefficientHomK ρ M` and
  `harrisCoefficientHomLie M hGK.2.2.2` (`coefficientIntertwiners`), with bijective underlying
  map. If `P.eulerPoincare (harrisFactorMultiplicityK M) (harrisFactorMultiplicityLie M hξ) ≠ 0`,
  then `harrisUnitaryTensorCohomology ρ π ξK ξ i` is nontrivial for some `i ≤ 2(n - 1)`.
  The proof takes `i` from `exists_nontrivial_of_eulerPoincare_ne_zero`, transports the
  nontrivial group `H^i(𝔤𝔩_n(ℂ), K₁; P_K ⊗ S)` along the isomorphism induced by the bijective
  intertwiner `e ⊗ 1_S` (`tensorRightCoefficientIntertwiners`, `cohomologyEquivOfBijective`)
  to `H^i(𝔤𝔩_n(ℂ), K₁; Hom_{K'}(M^*, V) ⊗ S)`, and concludes with
  `nontrivial_harrisUnitaryTensorCohomology_iff_hom`.
- `exists_nontrivial_harrisUnitaryTensorCohomology_of_hasTrace`: in the same situation, let
  `(φ, f)` satisfy
  `IsNoncompactPlaceTestPair κ (harrisFactorMultiplicityK M) (harrisFactorMultiplicityLie M hξ) μG μU φ f`
  for some `κ`. If `HasTrace P.action μU f 1 t` with `t ≠ 0`, then
  `harrisUnitaryTensorCohomology ρ π ξK ξ i` is nontrivial for some `i ≤ 2(n - 1)`.

No finiteness, admissibility or irreducibility is assumed of `V`; the hypothesis on `V` is the
bijective intertwiner `e`.

## Scope

The module does not construct the intertwiner `e`: it does not show that `Hom_{K'}(M^*, V)` is
the module of `K₁`-finite vectors of a unitary representation of the factor at `d` when `V` is
the module of `K₀,∞`-finite vectors of an irreducible unitary representation of the product
group. It does not prove the trace identity of Corollaire 3.11 (that is the hypothesis
`NoncompactPlacePair`), and it treats only the factor at `d`; the definite factors away from `d`
enter only through `M`.
