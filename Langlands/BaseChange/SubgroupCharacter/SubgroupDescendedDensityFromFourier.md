# Local density of the descended character of an open subgroup

The module `Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedDensityFromFourier` proves
that, for an open subgroup `K` of `GL_n(F)` of finite index containing the commutator subgroup
and a semisimple element `s ∈ K`, the descended character distribution of an irreducible
admissible representation of `K` has a locally integrable density near `0` on the centralizer
of `s`. It assumes two assertions about the Lie algebra: Fourier regularity and conic
finiteness for distributions invariant under an open subgroup of finite index of the units. The
module follows the Library's `cyclicDescendedDensityFromFourier` (module
`Langlands.BaseChange.TwistedCharacter.CyclicDescendedDensityFromFourier`) in the case without
a field automorphism, with the group `K` in place of `GL_n(E)`.

Notation. For an `F`-algebra automorphism `α` of `A`, `S = adjointFixedAlgebra α` is the
subalgebra fixed by `α`, `U = adjointConjugationDomain α` the open subset of `S` where the
descent applies, and `U_K = subgroupConjugationDomain α K` the points `y ∈ U` with `1 + y ∈ K`.
`subgroupFixedUnits α K` is the subgroup of the units of `S` lying in `K`. These are from the
module `Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent`.
`IsSubgroupConjugationInvariant Γ D` (module
`Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution`) says that
`D (f ∘ Ad u) = D f` for every `u ∈ Γ` and every test `f`. `SubgroupExponentialTestAgreement`
and `subgroupNormSlice` are described with the modules
`Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedFourierVanishing` and
`Langlands.BaseChange.SubgroupCharacter.SubgroupCompactDescent`.

## Exponential cutoff

For a closed set `C` of a normed ring `A` on which `x ↦ exp x - 1` is an open embedding (`he`),
the Library's `exponentialCutoffDistribution hC he T` is the distribution `f ↦ T (f̃)`, where
`f̃` is the restriction of `f` to `C` moved by `exp - 1`, and extended by zero.

- `exponentialCutoffDistribution_chart hC he T hi hj hC₀ hEval g`: let `i, j : K → A` be open
  embeddings of a topological space `K` with `i k ∈ C` (`hC₀`) and `exp (i k) - 1 = j k`
  (`hEval`) for all `k`. Then, for every test `g` on `K`, the cutoff of `T` evaluated on `g`
  extended along `i` equals `T` evaluated on `g` extended along `j`. This is a public copy of a
  private lemma of the module `Langlands.BaseChange.TwistedCharacter.AdjointExponentialCutoff`.
- `exp_sub_one_conjugationHomeomorph u x`: for a finite-dimensional normed algebra `A` over a
  complete nontrivially normed field `F` of characteristic zero, a unit `u` and `x ∈ A`,
  `exp (u x u⁻¹) - 1 = u (exp x - 1) u⁻¹`.
- `exponentialCutoffDistribution_subgroupInvariant hC Γ he T hT hCInv`: with `A` and `F` as in
  the previous item, if `T` is invariant under conjugation by a subgroup `Γ` of `Aˣ` (`hT`) and
  `C` is stable under conjugation by every element of `Γ` (`hCInv`), then the cutoff of `T` is
  invariant under conjugation by `Γ`.

`SubgroupExponentialCutoffStatement α K hK Γ C T₀ T` has as parameters a proper nontrivially
normed field `F` of characteristic zero; a complete, finite-dimensional normed `F`-algebra `A`
with ultrametric norm; an `F`-algebra automorphism `α` of `A`; a subgroup `K` of `Aˣ` with a
proof `hK` that `K` is open; a subgroup `Γ` of the units of `S`; a set `C ⊆ S`; a distribution
`T₀` on `S`; and a distribution `T` on `U_K`. It states: if `C` is clopen, contains `0` and lies
in `U_K`, `T₀` is invariant under conjugation by `Γ`, `T₀` agrees with `T` on the tests on `U_K`
supported in `C` (extended by zero to `S`), and `S` has a clopen exponential domain stable under
conjugation by all units of `S` (the Library's `InvariantExponentialDomainStatement S`), then
there is a distribution `D` on `S` such that

- `D` is invariant under conjugation by `Γ`;
- `SubgroupExponentialTestAgreement α K hK D T` holds;
- there is `δ > 0` such that for every `0 < t ≤ δ` with `t < 1`, `normUnitCongruence t ⊆ K` in
  `Aˣ` and the closed ball of radius `t` of `S` contained in `U`, and every homeomorphism `E`
  from the closed ball of radius `t` of `S` onto `normUnitCongruence t` of the units of `S` with
  `E x = exp x`, the Library's `ExponentialTraceChartAgreement` holds for `D` and `T₀` along `E`
  and the embedding `y ↦ subgroupNormSlice y` into `S`.

`subgroupExponentialCutoff α K hK Γ C T₀ T` proves it. `D` is the exponential cutoff of `T₀`
from the invariant exponential domain. Its invariance under `Γ` is
`exponentialCutoffDistribution_subgroupInvariant`. Both agreements follow from
`exponentialCutoffDistribution_chart` for the two embeddings `E⁻¹` and `subgroupNormSlice`, once
`t` is so small that the ball lies in `C` and in the exponential domain. For the agreement with
`T`, a test transported by `subgroupNormSlice` is supported in `C`, and on such tests `T₀`
agrees with `T`.

## The local density statement

`SubgroupGLDescendedLocalDensityStatement.{u, w}` is the assertion: for every nonarchimedean
local field `F` of characteristic zero in universe `u` and every `n`, with `M_n(F)` normed by
the Library's `finiteAlgebraNormedRing` and `GL_n(F)` given its Borel structure, let `K` be an
open subgroup of `GL_n(F)` of finite index containing the commutator subgroup. Let `π` be an
irreducible admissible representation of `K` on a complex vector space `W` in universe `w`,
`s ∈ K`, and `α` an `F`-algebra automorphism of `M_n(F)` that is conjugation by `s` and is
semisimple as a linear map. Let `ν` be a left and right Haar measure on `K`, and `ρ` an
additive Haar measure on `S` for its Borel structure. Let `P` be a linear map from the tests on
`K × U_K` to the tests on `K` that is a test pushforward for `ν × ρ|_{U_K}` and `ν` along
`subgroupSliceConjugation α K s`, the map `(g, y) ↦ g s (1 + y) g⁻¹`. Let `T` be a distribution
on `U_K` with `Θ_π ∘ P = ν ⊗ T`, where `Θ_π` is the character distribution of `π` for `ν`. Let
`C ⊆ U_K` be clopen with `0 ∈ C`, and `T₀` a distribution on `S` invariant under conjugation by
`subgroupFixedUnits α K`, supported in `C`, that agrees with `T` on the tests on `U_K` supported
in `C`. Then there are an open set `V ⊆ S` containing `0` and a function `θ` on `S`, locally
integrable on `V` for `ρ`, with `T₀ f = ∫ θ y f y dρ(y)` for every test `f` supported in `V`.

These are the hypotheses and conclusion of the Library's `CyclicGLDescendedLocalDensityStatement`
(module `Langlands.BaseChange.TwistedCharacter.DescendedLocalDensityReduction`) without the
field automorphism, with `K` in place of `GL_n(E)`, the untranslated slice map of `K`, and
invariance of `T₀` under `subgroupFixedUnits α K` only. They match the output of the
semisimple descent `subgroupSemisimpleDescent` of the module
`Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent`.

`SubgroupDescendedDensityFromFourierStatement.{u, w}` is the implication
`LieAlgebraSubgroupFourierRegularityStatement.{u, u} →
LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, u} →
SubgroupGLDescendedLocalDensityStatement.{u, w}`. The two hypotheses are from the modules
`Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityStatement` and
`Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessStatement`.
For a finite-dimensional semisimple algebra `A` over a nonarchimedean local field of
characteristic zero and an open subgroup `Γ` of `Aˣ` of finite index containing the commutator
subgroup, they assert, respectively, that the Fourier transform of a `Γ`-invariant distribution
with support in the closure of the conjugates of a compact set is a locally integrable function,
and conic finiteness for the `Γ`-invariant distributions.

## The proof

`subgroupDescendedDensityFromFourier` follows the proof of `cyclicDescendedDensityFromFourier`,
with `Γ = subgroupFixedUnits α K`:

1. `Γ` is open in the units of `S`, because `K` is open and the inclusion of units is
   continuous. It has finite index, being a preimage of `K`. It contains the commutator subgroup,
   because the inclusion maps commutators to commutators and `K` contains the commutator
   subgroup of `GL_n(F)`.
2. `subgroupExponentialCutoff`, with the Library's `invariantExponentialDomain`, gives a
   `Γ`-invariant distribution `Dexp` on `S` agreeing in small exponential charts with `T` and
   with `T₀`.
3. The centralizer `S` is a semisimple algebra (`isSemisimpleRing_adjointFixedAlgebra`) with the
   invariant trace pairing `adjointFixedTracePairing α`. The Library's
   `localAlgebraCharacteristicHoweData` gives the compact set whose conjugates contain the
   elements of characteristic size at most `1`. The conic finiteness hypothesis applied to `Γ`
   gives conic finiteness. With these, `subgroupCharacteristicHoweRestriction` (module
   `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicHoweRestriction`) gives a
   cone `V` of characteristic directions.
4. `subgroupDescendedFourierVanishing` gives the vanishing of the Fourier transform of `Dexp`
   on the dual lattice cosets of large norm outside `V`. The exponential product assertions it
   uses are the Library's `exponentialStraighteningFromConjugators` with
   `smallExponentialConjugators`, for `M_n(F)` and for `S`.
5. The Fourier transform of `Dexp` is `Γ`-invariant (`subgroupFourierConjugation`, module
   `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierLocalDensity`), so the Howe
   restriction replaces it, on the tests invariant under a compact open subgroup `M`, by a
   `Γ`-invariant distribution of compact support modulo conjugation.
6. `exists_density_on_subgroup_of_subgroupFourierAgreement`, with the Fourier regularity
   hypothesis, gives a locally integrable density of `Dexp` on the annihilator of `M`.
7. For a small radius `q` (with `normUnitCongruence q ⊆ K`, by
   `exists_normUnitCongruence_subset_subgroup`), the Library's `exponentialCongruenceHaar` and
   `exponentialDensityTransfer` carry this density through the exponential chart to `T₀` on the
   image of `normUnitCongruence q` under `subgroupNormSlice`, an open neighbourhood of `0` in
   `S`.

## Origin

The argument is the proof of Clozel's Lemma 12 for the identity component, in Clozel,
*Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987), §3, printed
pp. 162–165 (https://doi.org/10.4153/CJM-1987-008-3), following Harish-Chandra's method for the
local summability of characters: Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups*, with notes by S. DeBacker and P. J. Sally, Jr., University Lecture
Series 16, AMS, 1999 (https://doi.org/10.1090/ulect/016), Theorem 16.3. For an open subgroup
`K` of finite index containing the commutator subgroup, the descended distribution is invariant
only under the units of the centralizer lying in `K`. The Lie algebra assertions are therefore
used for that subgroup of the units in place of the whole unit group.
