# Character densities at semisimple points of an open subgroup

The module `Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDensityRecovery` proves
that, for an open subgroup `K` of `GL_n(F)` of finite index containing the commutator subgroup,
the local density at zero of the descended character distributions gives, at every semisimple
point `s ∈ K`, a local character density on an open neighbourhood of `s`. Here `s` is
semisimple when conjugation by `s` is a semisimple operator on the matrix algebra. The module
follows the Library's `semisimpleDensityRecovery` (module
`Langlands.BaseChange.TwistedCharacter.SemisimpleDensityRecovery`) and
`twistedCharacterFromDescendedLocalDensity` (module
`Langlands.BaseChange.TwistedCharacter.DescendedLocalDensityReduction`) in the case without a
field automorphism, with the group `K` in place of `GL_n(E)`.

Notation. For an `F`-algebra automorphism `α` of `R`, `S = adjointFixedAlgebra α` is the
subalgebra fixed by `α`, `U = adjointConjugationDomain α` the open subset of `S` where the
descent applies, and `U_K = subgroupConjugationDomain α K` the points `y ∈ U` with `1 + y ∈ K`.
`subgroupSliceConjugation α K s` is the map `(g, y) ↦ g s (1 + y) g⁻¹` from `K × U_K` to `K`.
These are from the module `Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent`.
`unitConjugationAlgEquiv u` is the algebra automorphism `x ↦ u x u⁻¹` (module
`Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization`).

## Densities on products and open subsets

These are public copies of private lemmas of the module
`Langlands.BaseChange.TwistedCharacter.SemisimpleDensityRecovery`.

- `locallyIntegrable_comp_snd_prod_of_integrable μ ξ θ hθ`: let `X, Y` be locally compact
  spaces, `X` second countable, `μ` a measure on `X` finite on compact sets, `ξ` a σ-finite
  measure on `Y` and `θ : Y → ℂ` integrable for `ξ`. Then `θ ∘ Prod.snd` is locally integrable
  for `μ × ξ`.
- `tensor_ofMeasure_apply_of_localDensity μ ξ θ hθ T hT f hf`: let moreover `X, Y` be Hausdorff,
  second countable and Borel. If a distribution `T` on `Y` equals `f ↦ ∫ θ f dξ` on the tests
  supported in `V ⊆ Y` (`hT`), then the tensor product of `μ` (as a distribution) with `T`
  equals `∫ θ(z.2) f(z) d(μ × ξ)(z)` on every test `f` on `X × Y` supported in `X × V`.
- `openSubsetLocalDensity hU hC hW hyC hyW ν T₀ T θ hθ hTW hTC hyU`: let `Y` be a Hausdorff,
  locally compact, totally disconnected Borel space with a measure `ν`, `U, C, W` open subsets of
  `Y` and `y₀ ∈ U ∩ C ∩ W`. Let `T₀` be a distribution on `Y` with the density `θ`, locally
  integrable on `W`, on the tests supported in `W`, and `T` a distribution on `U` with
  `T₀ (extendZero f) = T f` for the tests `f` on `U` supported in `C`. Then there are an open
  neighbourhood `V` of `y₀` in `U` and a function `ρ` on `U`, integrable for the restriction
  `ν.comap Subtype.val` of `ν` to `U`, such that `T f = ∫ ρ f` on the tests supported in `V`.

## Recovery on an open subgroup

`subgroupSliceConjugation_one_zero α K s h0`: for a proper nontrivially normed field `F`, a
finite-dimensional normed `F`-algebra `R`, an `F`-algebra automorphism `α` of `R`, a subgroup `K`
of `Rˣ`, `s ∈ K` and `h0 : 0 ∈ U_K`, the descent map sends `(1, 0)` to `s`.

`SubgroupDensityRecoveryStatement α K s ν ρ D` has as parameters a proper nontrivially normed
field `F`; a complete, finite-dimensional normed `F`-algebra `R`; an `F`-algebra automorphism
`α` of `R`; a subgroup `K` of `Rˣ`; an element `s ∈ K`; a measurable structure on `Rˣ` that is
its Borel structure; a measurable structure on `S`; the instances that `K` is Hausdorff, locally
compact, totally disconnected and second countable; a measure `ν` on `K` that is finite on
compact sets, positive on nonempty open sets and σ-finite; an additive Haar measure `ρ` on `S`;
and a distribution `D` on `K`. It states: suppose `K` is open (with proof `hK`); `P` is a linear
map from the tests on `K × U_K` to the tests on `K` that is a test pushforward
(`SchwartzBruhat.IsTestPushforward`) for `ν × ρ|_{U_K}` and `ν` along
`subgroupSliceConjugation α K s`; `D ∘ P` is `ν` tensored with a distribution `T` on `U_K`; `C`
is an open neighbourhood of `0` in `S` contained in `U_K`; a distribution `T₀` on `S` satisfies
`T₀ (extendZero f) = T f` for the tests `f` on `U_K` supported in `C`; `W` is an open
neighbourhood of `0` in `S`; and `T₀` has on the tests supported in `W` a density `θ` locally
integrable on `W` for `ρ`. Then there are an open neighbourhood `A` of `s` in `K` and a function
`η` on `K`, integrable for `ν`, with `D f = ∫ η f dν` for every test `f` on `K` supported in `A`.

`subgroupDensityRecovery α K s ν ρ D` proves `SubgroupDensityRecoveryStatement α K s ν ρ D`
when moreover `R` is totally disconnected and second countable and the measurable structure on
`S` is its Borel structure. The proof follows `semisimpleDensityRecovery`:
`openSubsetLocalDensity` gives a density `θ'` of `T` near the zero slice point on an open set
`V`; `θ' ∘ Prod.snd` is a locally integrable density of `D ∘ P` on `K × V` by
`tensor_ofMeasure_apply_of_localDensity`; and the Library's `pushforwardLocalDensity` gives a
density of `D` near the image of `(1, 0)`, which is `s` by `subgroupSliceConjugation_one_zero`.

`isCharacterDensityOn_of_borelHaar μ hli htr` is the Library's `isCharacterDensityOn_of_oneHaar`
for a Haar measure `μ` on any measurable structure of `G` that is its Borel structure (such as
the subspace structure on a subgroup), for a second-countable, Hausdorff, locally compact,
totally disconnected topological group `G` and an admissible representation of `G`. The proof
replaces the measurable structure by the Borel structure, to which it is equal.

## General linear groups

`SubgroupGLSemisimpleLocalDensityStatement.{u, w}` states: for every nonarchimedean local field
`F` of characteristic zero in universe `u`, every `n`, every open subgroup `K` of `GL_n(F)` of
finite index containing the commutator subgroup, every irreducible admissible complex
representation `π` of `K` on a space in universe `w`, and every `s ∈ K` such that the operator
`unitConjugationAlgEquiv s` of `M_n(F)` is semisimple, there are an open neighbourhood `A` of `s`
in `K` and a function `Θ` on `K` with `IsCharacterDensityOn π hπ Θ A` (the Library's local
character density for every Haar measure on `K`, module
`Langlands.BaseChange.TwistedCharacter.LocalCharacterDensity`).

`SubgroupSemisimpleDensityFromDescentStatement.{u, w}` is the implication
`SubgroupGLDescendedLocalDensityStatement.{u, w} → SubgroupGLSemisimpleLocalDensityStatement.{u, w}`.
The hypothesis, from the module
`Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedDensityFromFourier`, is the local
density at zero of the cut-off slice distribution of the semisimple descent of the character
distribution, for every Haar measure on `K` that is also right invariant.

`subgroupSemisimpleDensityFromDescent` proves it. Let `α = unitConjugationAlgEquiv s` and let
`μ` be a Haar measure on `GL_n(F)`; it is right invariant by the Library's
`generalLinear_haar_rightInvariant`, so its restriction `ν` to the open subgroup `K` is a left
and right Haar measure, and the character distribution `D` of `π` for `ν` is invariant under
conjugation (the Library's `Character.distribution_isConjugationInvariant`). The trace pairing
on `S` is invariant (the Library's `adjointFixedTracePairing` lemmas), so an additive Haar
measure `ρ` on `S` is preserved by conjugation (`pairingHaarPreservation`).
`subgroupSemisimpleDescent` then gives the test pushforward `P`, the slice distribution `T`, the
clopen neighbourhood `C` and the cut-off distribution `T₀` invariant under the units of `S` in
`K`. The hypothesis gives a density of `T₀` near `0`, `subgroupDensityRecovery` a density of `D`
near `s` for `ν`, and `isCharacterDensityOn_of_borelHaar` the local character density.

## Origin

The descent and recovery at a semisimple point are the reduction of the local summability of a
character to a neighbourhood of zero in the centralizer: Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, with notes by S. DeBacker and P. J. Sally, Jr.,
University Lecture Series 16, AMS, 1999 (https://doi.org/10.1090/ulect/016), proof of
Theorem 16.3; Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39
(1987), §3 (https://doi.org/10.4153/CJM-1987-008-3). For an open subgroup `K` of finite index,
the descent uses only conjugation by elements of `K`.
