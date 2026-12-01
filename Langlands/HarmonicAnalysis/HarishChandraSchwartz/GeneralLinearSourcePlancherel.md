# The Plancherel theorem of Waldspurger for `GL_n` at `GL_n(𝒪_F)`

This module states the main theorems of Waldspurger (2003) for the general
linear group \(\mathrm{GL}_n\) over a nonarchimedean local field, with the
diagonal torus, a reference cocharacter with strictly decreasing coordinates
and the special maximal compact subgroup \(\mathrm{GL}_n(\mathcal O_F)\):
both assertions of Théorème VII.2.5, Théorème VIII.1.1 and formula VIII.1 (3).
Here the hypotheses on the compact subgroup are conclusions. The module also
states the implication that derives this statement from the corresponding
statements for every connected reductive group at a special-vertex compact.
It states both and proves neither.

## Names

Both declarations of the module are in the namespace
`Langlands.HarishChandraSchwartz`. The other names on this page are in the
following namespaces.

- `Langlands.GroupScheme.GeneralLinear`: `groupScheme`, `diagonalTorus`,
  `cocharacterCoordEquiv`, `standardIntegralModel`,
  `isMaximalSplitTorus_diagonalTorus` and
  `isGenericCocharacter_diagonalTorus_iff`, written on this page with the
  prefix `GeneralLinear.`.
- `Langlands.GroupScheme`: `isConnectedReductive_generalLinear`,
  `standardParabolicPoints` and
  `SemistandardSpectralFiberFinitenessStatement`.
- `Langlands.HarishChandraSchwartz`: `WeakExpansion.IsSpecialVertexCompact`,
  `rationalXi`, `RationalSchwartzSpace`, `SquareIntegrableWeight`,
  `HasTemperedCoefficients`, `rationalXiSquareIntegrable_of_upperBound`,
  `rationalXiUpperBound`, and the five general statements
  `RationalSourceComponentContinuityStatement`,
  `RationalSourceSynthesisIsometryStatement`,
  `RationalSourceSynthesisInverseStatement`,
  `RationalSourceSynthesisSurjectivityStatement` and
  `RationalSourceCharacterInversionStatement`.
- `Langlands.HarishChandraSchwartz.RationalSemistandard`: the names with the
  prefixes `SynthesisIsometry.`, `SynthesisInverse.`, `GlobalSynthesis.` and
  `FourierInversion.`, and `chosenLeviModel`, `CompactData`,
  `WeylSectionComparisonData`, `OrbitPacketData` and
  `temperedInductionAt`.
- `Langlands.Plancherel`: `RationalDynamicSource.ambientHaar`.
- `Langlands.BruhatTits.SpecialCompact`: `SpecialCompactProperties`.

## The statement for `GL_n`

`GeneralLinearSourcePlancherelStatement` quantifies over a nonarchimedean
local field `F` of any characteristic, a natural number `n`, and a
cocharacter `ν` of the split torus `ULift (Fin n)` over `F` whose
coordinates `GeneralLinear.cocharacterCoordEquiv (Fin n) F ν` are strictly
decreasing. At these data it fixes

- the group `G = GeneralLinear.groupScheme (Fin n) F`, which is connected
  reductive by `isConnectedReductive_generalLinear` and locally of finite
  type because it is smooth;
- the diagonal torus `i = GeneralLinear.diagonalTorus (Fin n) F`, a maximal
  split torus by `GeneralLinear.isMaximalSplitTorus_diagonalTorus`;
- the genericity of `ν`, which holds by
  `GeneralLinear.isGenericCocharacter_diagonalTorus_iff` because strictly
  decreasing coordinates are pairwise distinct. The positive system of `ν`
  determines the minimal parabolic `standardParabolicPoints i ν ∅`.

It then asserts, for every open subgroup `K` of `G(F)` whose underlying
subgroup is the group of integral points of
`GeneralLinear.standardIntegralModel 𝒪[F] F (Fin n)`, that is
\(K=\mathrm{GL}_n(\mathcal O_F)\):

1. `K` is compact (`hK`), forms an Iwasawa pair with
   `standardParabolicPoints i ν ∅` (`hPK`), has the special compact
   properties `SpecialCompactProperties F i ν K` (`hspecial`), and satisfies
   `WeakExpansion.IsSpecialVertexCompact ν hi K`. The last is the hypothesis
   on the compact subgroup in each of the five general statements: there are
   a centralizer datum and apartment data for `i` satisfying the apartment
   axioms and with bounded open stabilizers, and a special vertex of the
   apartment whose compact subgroup has the special compact properties and
   equals `K`. The first three are existential: their proofs enter the
   types of the conclusions below.
2. For every matrix representation `ρ` of `G` that is a closed embedding,
   every family of split components `a p` of the chosen Levi models with
   the instances of the general statements, every family of Haar measures
   `mu p` on the quotients of the Levis by their split centers that are
   invariant under inversion and equal to
   `(chosenLeviModel p).sourceQuotientHaar (a p) K hK` (the image of
   `K ∩ M` has mass one), all compact pictures `d p` with
   `(d p).compact = K`, the finiteness `hindex` of the index of every split
   valuation image, every Weyl section comparison
   `C : WeylSectionComparisonData a ha mu d hG` and all packet data `Q t`
   for the presentations of `C` with `(Q t).compact = K`, four assertions
   hold:
   - `SynthesisIsometry.SynthesisIsometryStatement hG a ha mu d hindex C Q hK hPK ρ`,
     the first assertion of Théorème VII.2.5: the synthesis `κ` is an
     isometry from the invariant families
     \(C^\infty(\Theta)_{\mathrm{inv}}\) to the Schwartz space with the
     product \((\ ,\ )_G\) for the Haar measure giving `K` mass one;
   - `SynthesisInverse.SynthesisInverseStatement hG a ha mu d hindex C Q hK hPK ρ`,
     the second assertion: the Fourier family of `κ(ψ)` is `ψ`;
   - there is a proof `hsynth` of
     `GlobalSynthesis.SchwartzMembershipStatement` at these data (the
     weighted synthesis of every smooth family is in the Schwartz space),
     and with it
     `FourierInversion.SynthesisSurjectivityStatement`, Théorème VIII.1.1:
     the synthesis `κ` built from `hsynth`, `hspecial` and the equalities of
     compacts is surjective onto `RationalSchwartzSpace hK hPK ρ`;
   - there are proofs `hT` and `hsw` and with them
     `FourierInversion.CharacterInversionStatement`, formula VIII.1 (3) for
     the Haar measure `RationalDynamicSource.ambientHaar K hK`. Here `hT`
     states that for every semistandard index `p` and every irreducible
     admissible complex representation of the Levi that is
     square-integrable modulo the split center for `mu p`, its normalized
     parabolic induction to `G` has tempered coefficients for
     `rationalXi hK hPK` and the height of `ρ`; and `hsw` states
     `SquareIntegrableWeight` for the same Haar measure, spherical function
     and height.

The first two assertions are the Library propositions, which keep their own
premises: maximality of the torus, the fiber finiteness
`SemistandardSpectralFiberFinitenessStatement`, genericity of `ν`, the
special compact properties, the equalities of compacts, the Schwartz
membership of the weighted synthesis, the source normalization of `K` and of
the Levi quotient measures, the `L²` weight condition and the nonnegativity
of the density; the inverse identity also assumes the modular normalization,
the tempered coefficients `hT` and the dense positivity of the density.
`GlobalSynthesis.SchwartzMembershipStatement` likewise keeps the fiber
finiteness, maximality, genericity, the special compact properties and the
equalities of compacts as premises. The surjectivity and the character
inversion have no premises beyond their arguments.

The statement has no hypothesis on the group, the torus, the cocharacter or
the compact subgroup: they are the general linear data above, and the
properties of `K` are asserted.

## The reduction

`GeneralLinearSourcePlancherelReductionStatement` is the implication

```
RationalSourceComponentContinuityStatement →
  RationalSourceSynthesisIsometryStatement →
    RationalSourceSynthesisInverseStatement →
      RationalSourceSynthesisSurjectivityStatement →
        RationalSourceCharacterInversionStatement →
          GeneralLinearSourcePlancherelStatement
```

Its hypotheses are, for every connected reductive group over a
nonarchimedean local field with a maximal split torus, a generic cocharacter
and a compact open subgroup `K` that is a special-vertex compact
(`WeakExpansion.IsSpecialVertexCompact`) and forms an Iwasawa pair with the
minimal parabolic, at the measures normalized by `K`: the continuity of the
wave-packet map of Proposition VI.3.1, the two assertions of Théorème
VII.2.5, Théorème VIII.1.1 and formula VIII.1 (3). The surjectivity
statement takes `hsynth` and `hspecial` as arguments, and the character
inversion statement takes `hT` and `hsw`; at `GL_n(𝒪_F)` these come from
the continuity and from theorems of the Library, not from the other
hypotheses. So the implication is not only a specialization of the general
statements: it also uses that the compact hypotheses hold at
`GL_n(𝒪_F)` (the modules `GeneralLinearPacketCompactProof` and
`GeneralLinearIntegralCompactProof` prove them), that the Schwartz
membership follows from the component continuity
(`GlobalSynthesis.schwartzMembership_of_componentContinuity`), and that
`hT` and `hsw` hold at a compact with the special compact properties and a
closed height (`temperedInductionAt`, and
`rationalXiSquareIntegrable_of_upperBound` with `rationalXiUpperBound`).

The field universe `u` and the universe `uV` of the carriers of the
representations are independent.

## Origin

Waldspurger works with an arbitrary connected reductive group over a
nonarchimedean local field and a maximal compact subgroup `K` that is the
stabilizer of a special point of the apartment of the fixed maximal split
torus (I.1, printed p. 240); the Haar measures are normalized by `K`. For
`GL_n` with the diagonal torus, `GL_n(𝒪_F)` is such a subgroup. Theorems
VII.2.5 and VIII.1.1 and formula VIII.1 (3) at these data are therefore
instances of the source's theorems, and the statement collects them. The
continuity of Proposition VI.3.1 is the source's construction of `κ` as a
map into the Schwartz space. The source does not state the `GL_n` case or
the reduction separately.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the maximal compact subgroup `K`, stabilizer of a
  special point, and the Haar measures normalized by it.
- Proposition VI.3.1, printed p. 302: `f_ψ ∈ C(G)` and continuity of
  `ψ ↦ f_ψ`.
- Théorème VII.2.5, printed p. 320: `κ` is an isometry of
  \(C^\infty(\Theta)_{\mathrm{inv}}\) onto its image, and
  \(\psi_{\kappa(\psi)}[\mathcal O,P]=\psi[\mathcal O,P]\).
- VIII.1, printed p. 320: Théorème VIII.1.1 (`κ` is surjective) and the
  formula (3).
