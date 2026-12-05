# Fourier transform and local density under a subgroup of units

The module `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierLocalDensity` restates two
Library results for distributions on an algebra `A` that are invariant under conjugation by a
subgroup `Γ` of `Aˣ` only: `fourierConjugation` (module
`Langlands.HarmonicAnalysis.UnitConjugation.FourierConjugation`) and
`exists_density_on_subgroup_of_fourierAgreement` (module
`Langlands.HarmonicAnalysis.UnitConjugation.FourierLocalDensity`). They are steps of the
semisimple descent for a distribution on the centralizer of a semisimple element that is
invariant only under the units of the centralizer lying in a given open subgroup, as for the
subgroups `det⁻¹(N)` of `GL_n(F)`.

`IsSubgroupConjugationInvariant Γ D` and `subgroupInvariantSupportedIn Γ ω` are from the module
`Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution`: the first says that
`D (f ∘ Ad u) = D f` for every `u ∈ Γ` and every test `f`; the second is the space of
`Γ`-invariant distributions vanishing on the tests that vanish on the closure of the union of the
conjugates `u ω u⁻¹` over all units `u ∈ Aˣ`.

## Fourier transform of a `Γ`-invariant distribution

`subgroupFourierConjugation μ he Γ D hμ heInv hD`: let `A` be a topological ring with a Borel
measurable structure, `μ` an additive Haar measure on `A`, `e` a self-dual bicharacter (`he`),
`Γ ≤ Aˣ` and `D` a distribution on `A`. Assume that conjugation by every `u ∈ Γ` preserves `μ`
(`hμ`) and `e`, that is `e (u x u⁻¹) (u y u⁻¹) = e x y` (`heInv`), and that `D` is invariant under
conjugation by `Γ` (`hD`). Then the Fourier transform `(bicharacterFourierSB μ he).dualMap D`,
the distribution `g ↦ D (ĝ)` with `ĝ x = ∫ e x y g y dμ(y)`, is invariant under conjugation by
`Γ`.

The proof is that of `fourierConjugation`: for `u ∈ Γ`, the change of variables `y ↦ u y u⁻¹`
in the Fourier integral shows that the transform of `g ∘ Ad u` is `ĝ ∘ Ad u`, and `D` is invariant
under `Ad u`.

## Local density from Fourier agreement

`exists_density_on_subgroup_of_subgroupFourierAgreement hHC Γ hΓo hΓi hΓc ψ hB μ L hω D S hS
hAgree`: let `F` be a nonarchimedean local field of characteristic zero and `A` a
finite-dimensional semisimple `F`-algebra with its module topology and a Borel measurable
structure. Let `hHC` be the assertion `LieAlgebraSubgroupFourierRegularityStatement` (module
`Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityStatement`), `Γ ≤ Aˣ` an
open subgroup (`hΓo`) of finite index (`hΓi`) containing the commutator subgroup of `Aˣ` (`hΓc`),
`ψ` a unitary additive character of `F`, `B` an invariant pairing on `A` (`hB`), `μ` an additive
Haar measure, `L` an additive subgroup of `A`, `ω ⊆ A` compact (`hω`), and `D`, `S` distributions
on `A` with `S ∈ subgroupInvariantSupportedIn Γ ω` (`hS`). Assume that the Fourier transform
`distributionFourier ψ hB.isSymm hB.nondegenerate μ D` agrees with `S` on every test invariant
under translation by the annihilator of `L` for the bicharacter `x, y ↦ ψ(B(x, y))` (`hAgree`).
Then there is a function `θ`, locally integrable for `μ`, with `D f = ∫ θ x f x dμ(x)` for every
test `f` supported in `L`.

The proof is that of `exists_density_on_subgroup_of_fourierAgreement`, with the assertion for
`Γ` applied to `S` in place of the assertion `LieAlgebraFourierRegularityStatement` for all of
`Aˣ`: it gives a locally integrable density for the Fourier transform of `S`, which
`fourierRestrictionDensity` transfers to `D` on the tests supported in `L`.

## Source

The Fourier regularity assertion is the local summability clause of Harish-Chandra's
Theorem 4.4 (printed p. 31) for the Lie algebra: Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, with notes by S. DeBacker and P. J. Sally, Jr.,
University Lecture Series 16, AMS, 1999 (https://doi.org/10.1090/ulect/016). Its form for an
open subgroup of finite index containing the commutator subgroup is the one needed in the
descent for the subgroups `det⁻¹(N)` of `GL_n(F)`, which follows Clozel, *Characters of
non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987), §3
(https://doi.org/10.4153/CJM-1987-008-3).
