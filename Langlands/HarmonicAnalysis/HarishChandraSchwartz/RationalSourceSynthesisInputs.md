# The wave-packet inputs of VIII.4.1 at the source compact and measures

This module states four results of Waldspurger (2003) about the Library's
actual semistandard wave packets, each closed over all data and specialized
to one normalization: a compact `K` that is the fixer of a special vertex, the
quotient Haar measures of the Levi subgroups normalized by `K`, and compact
pictures and density data that all use `K`. It states them and their
conjunction; it proves none of them.

| Declaration | Source | Content |
| --- | --- | --- |
| `RationalSourceComponentContinuityStatement` | Proposition VI.3.1 | every component wave packet is the restriction of a continuous linear map from the orbit-section space to the Schwartz space |
| `RationalSourceProperPacketIntegrabilityStatement` | Lemma VI.2.2, as used in VII.2 and in Lemma VIII.2.3 | on every proper component, a translated cuspidal Schwartz test times the density-weighted coefficient is integrable on the product of the group and the orbit |
| `RationalSourceSynthesisInverseStatement` | Theorem VII.2.5, second assertion | the Fourier family of the synthesis of an invariant family is that family |
| `RationalSourceProperOrbitSymmetryStatement` | Remark VIII.2.2 | on the proper components, the contragredient, the complex conjugate and the ambient unitary unramified twists act on the orbits compatibly with the orbit measure, the formal degree and the density, and the density is real |
| `RationalSourceSynthesisInputsStatement` | | the conjunction of the four |

All five are in the namespace `Langlands.HarishChandraSchwartz` and keep the
field universe `u` and the representation-carrier universe `uV` independent.

## The common data

Each statement quantifies over a nonarchimedean local field `F` of any
characteristic, an affine connected reductive group scheme `G` locally of
finite type over `F`, a maximal split torus `i : S ⟶ G` and a generic
cocharacter `ν`, which fixes the minimal semistandard parabolic. The further
data are:

- an open subgroup `K` of `G(F)` that is compact, satisfies the Iwasawa
  decomposition with the minimal parabolic `standardParabolicPoints i ν ∅`, and
  has `WeakExpansion.IsSpecialVertexCompact ν hi K`: it is the compact
  stabilizer of a special vertex of an apartment of the torus, with the
  published special compact properties (Waldspurger I.1);
- for every semistandard index `p`, a split component `a p` of the chosen
  closed Levi model, with finite-index valuation image, and the measure
  `mu p` on the quotient of the literal Levi by its split center, required to
  equal `(chosenLeviModel p).sourceQuotientHaar (a p) K hK`, the Haar measure
  giving the image of `K ∩ M` mass one;
- compact data `d p` for the compact pictures of the induced representations,
  with `(d p).compact = K`;
- a cocharacter presentation of every Levi, and for every full index
  `t = (P, 𝒪)` the scalar data `Q t : OrbitPacketData …` of the actual
  Plancherel density at the chosen representative of the orbit, with
  `(Q t).compact = K`.

The first three statements also take a matrix representation `ρ` of `G` that
is a closed immersion; it gives the height `rationalHeight ρ` of the Schwartz
space. The fourth statement does not involve a Schwartz space and takes no
`ρ`.

In `RationalSourceComponentContinuityStatement`,
`RationalSourceProperPacketIntegrabilityStatement` and
`RationalSourceProperOrbitSymmetryStatement` the cocharacter presentations
`rs` are arbitrary. `RationalSourceSynthesisInverseStatement` quantifies
instead over a Weyl section comparison
`C : WeylSectionComparisonData a ha mu d hG`, which defines the invariant
families, and uses its presentations `C.presentation`.

## The four statements

Each conclusion is an existing proposition of the Library at these data.

`RationalSourceComponentContinuityStatement` concludes
`GlobalSynthesis.ComponentContinuityStatement hG a ha mu d rs hindex Q K hK hPK ρ`:
for every full index `t` there is a continuous linear map from
`ComponentTopologicalSpace a ha mu d t` to
`RationalSchwartzSpace hK hPK ρ` whose values are the functions
`componentPacket … t (componentToSmooth … t v)`. The Schwartz weights are
`rationalXi hK hPK` for the same `K`. By
`GlobalSynthesis.schwartzMembership_of_componentContinuity` it implies that
the weighted synthesis of every smooth finite-support family is a Schwartz
function.

`RationalSourceProperPacketIntegrabilityStatement` concludes
`GlobalSynthesis.ProperPacketConvolutionIntegrabilityStatement … (RationalDynamicSource.ambientHaar K hK)`:
for every `f` in the cuspidal submodule of the Schwartz space, every proper
full index `t`, every smooth section `v` of its component and every `g`, the
functions

```
(h, ω) ↦ conj (test f g h) * (density t ω * coefficient t v ω h)
```

are integrable for the product of the Haar measure of `G(F)` giving `K` mass
one and the orbit measure `SourceMeasure.normalizedOrbitMeasure` of I.1 and
VI.3 (see "Why one compact"), for both tests
`h ↦ conj (f (g * h⁻¹))` and `h ↦ conj (f (h⁻¹ * g))`. In the source this
follows from the bound \(|E^G_P(\psi_\omega)(g)|\le C\,\Xi(g)\) of Lemma VI.2.2,
uniform on the orbit, and is the absolute convergence that allows the
exchange of the two integrals in VII.2 and in the proof of Lemma VIII.2.3.

`RationalSourceSynthesisInverseStatement` concludes
`SynthesisInverse.SynthesisInverseStatement hG a ha mu d hindex C Q hK hPK ρ`.
That proposition keeps its own premises: the inputs that define the synthesis
`κ` and the Fourier family (finite parabolic fibers, the special compact
properties, Schwartz membership, the `L²` weight condition, the modular
normalization and tempered coefficients of the induced representations), the
source compact and quotient Haar normalizations, and nonnegativity and dense
positivity of the density. Its conclusion is
\(\psi_{\kappa(\psi)}[\mathcal O,P]=\psi[\mathcal O,P]\) at every full index
and every inducing representative of the orbit, for every `ψ` in
`rationalSemistandardThetaInvariantSections C`.

`RationalSourceProperOrbitSymmetryStatement` concludes
`GlobalSynthesis.ProperOrbitSymmetryStatement a ha mu d hindex hG rs Q`: the
conjunction of `ProperOrbitCheckComparisonStatement`,
`ProperOrbitConjComparisonStatement`, `ProperOrbitTwistComparisonStatement`
and `ProperOrbitDensityRealStatement`. The first two give a permutation of
the unitary orbits of each proper parabolic and homeomorphisms of the orbits
sending the class of an inducing representative to that of its smooth
contragredient, respectively its complex conjugate; the third gives, for each
unitary unramified character `χ` of `G(F)`, a homeomorphism of each orbit
given by the twist with the restriction of `χ` to the Levi. Each preserves
the orbit measure `SourceMeasure.normalizedOrbitMeasure`, matches the formal
degrees and carries
the density to the density. The fourth says that the density is real on the
proper orbits.

## Why one compact

The parameterized propositions accept compact pictures `d`, density data `Q`,
quotient measures `mu` and a Schwartz weight that need not be related. The
source fixes one special maximal compact subgroup `K` (I.1, printed p. 240)
and gives every closed subgroup `H` of `G` the Haar measure with
`mes(H ∩ K) = 1`. This choice fixes the Haar measures of `G`, of the Levi
subgroups and of their unipotent radicals, hence the Haar measure of each
Levi modulo its split center that defines the formal degrees; it also fixes
the compact pictures of the induced representations, the function `Ξ`, and
the Haar scales in the density of V.2.1. In the Lean, `mu p` is that quotient
Haar measure, the ambient measure is `RationalDynamicSource.ambientHaar K hK`,
and the density `GlobalForm.componentDensity` is built from the two analytic
continuations of intertwining operators carried by `Q t`, taken in the
compact picture of `(Q t).compact`. The statements here are therefore made at
the common compact only, and assert nothing for unrelated choices.

The measure on an orbit is not normalized by `K`, and `mu` does not set its
scale: `mu` enters the type of the orbit only through the discrete-series
condition. The source fixes it by two locally measure-preserving maps. The
group of unitary unramified characters of the split component `A_M` has the
Haar measure of total mass one, and the group `Im X(M)` of unitary unramified
characters of the Levi has the Haar measure for which the restriction
`Im X(M) → Im X(A_M)`, surjective with finite kernel, locally preserves
measures (I.1, printed p. 239). The orbit then has the measure for which the
twist map `χ ↦ ω ⊗ χ` from `Im X(M)` locally preserves measures (VI.3,
printed p. 302). The Lean uses exactly this measure,
`SourceMeasure.normalizedOrbitMeasure`: the character measure
`rationalUnitaryUnramifiedCharacterHaar` is the probability Haar measure
multiplied by the cardinality of the kernel of the restriction, and the orbit
measure is its image under the twist map divided by the cardinality of the
group of self-twists of `ω`
(`SourceMeasure.normalizedOrbitMeasure_eq_smul_map`,
`SourceMeasure.isLocallyMeasurePreserving_normalizedOrbitMap`). It is
determined by the split component `a p`, whose finite-index premise `hindex`
makes the kernel of the restriction finite, and involves no compact subgroup.

## Use

The proof of Proposition VIII.4.1 uses these four results about wave
packets: VI.3.1 places the proper wave packets in the Schwartz space, VII.2.5
computes their Fourier components, VIII.2.2 gives the compatibility of the proper
synthesis with the passage to \(\check f\), to \(\bar f\) and to \(f\chi\), and the convergence of VI.2.2 allows the computation of the
convolution of a cuspidal function with a proper wave packet in
VIII.2.3. This module contains no such derivation.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 239: the measures on the unitary unramified characters of
  the split component and of the Levi.
- I.1, printed p. 240: the special maximal compact subgroup and the
  normalization of the Haar measures of the closed subgroups.
- V.2 and Lemma V.2.1, printed p. 292: the function `μ`, regular and
  nonnegative on the orbit.
- Lemma VI.2.2, printed p. 298: the bound of the coefficient by `Ξ`.
- VI.3, printed p. 302: the measure on the orbit.
- Proposition VI.3.1, printed pp. 302–305: the wave packet is a Schwartz
  function and depends continuously on the section.
- VII.2, printed p. 319: the exchange of the group and orbit integrals.
- Theorem VII.2.5, printed p. 320.
- Remark VIII.2.2 and the proof of Lemma VIII.2.3, printed p. 322.
- Proposition VIII.4.1, printed pp. 327–328.
