# The Fourier data of the outer Levi at the source compact trace

This module constructs a term of
`RationalSemistandardLeviFourierData` (module
`RationalSemistandardFourierDetection`), the data on one actual outer Levi
subgroup that the detection argument of Waldspurger (2003), VIII.2.1, uses:
a model `M` of the Levi of a semistandard index `p` with its own maximal
split torus, compact, spherical function, Haar measure and height, the
constant term `f ↦ f^M` into the Schwartz space of `M`, and the Fourier
transform of `M` together with its match with the ambient Fourier
components. The construction takes every field from results of the Library
at the normalization of the source: all compacts and measures are those of
one special maximal compact subgroup `K` of `G` and its traces (I.1, printed
p. 240).

The declaration is
`Langlands.HarishChandraSchwartz.RationalSemistandardLeviFourierData.ofSourceCompacts`.

## Arguments

The ambient data are those of the structure: a compact open subgroup `K`
with `hK : IsCompact K`, an Iwasawa pair `hPK` for the minimal standard
parabolic subgroup of the generic cocharacter `ν` and `K`, a matrix
representation `ρ` of `G`, split components `a r` of the chosen Levi models
with quotient Haar measures `μR r`, and compact pictures `d r`, for every
semistandard index `r`. The ambient Haar measure of `G(F)` is
`RationalDynamicSource.ambientHaar K hK`, the Haar measure giving mass one
to `K`. The further arguments are

- `s : SemistandardLeviCompactTrace p K ν`: a Levi model `s.model` of `p` and
  a compact open subgroup `s.compact` of its rational points whose elements
  are exactly those mapped into `K` (`s.trace`), which is compact, has
  `SpecialCompactProperties` for the inherited maximal split torus and `ν`
  (`s.special`), for which `ν` is generic (`s.generic`), and which forms an
  Iwasawa pair with the minimal standard parabolic subgroup of the Levi
  (`s.iwasawa`);
- `hG : IsConnectedReductive G`, `hi : IsMaximalSplitTorus i`,
  `hν : IsGenericCocharacter i ν`;
- `hSpecial : SpecialCompactProperties F i ν K`, the special-compact
  properties of `K`;
- `hρ : IsClosedSubgroup ρ`: the matrix representation is a closed
  embedding;
- `hd : ∀ r, (d r).compact = K`: every ambient compact picture uses `K`;
- `hμ : ∀ r, μR r = (chosenLeviModel r).sourceQuotientHaar (a r) K hK`: every
  ambient quotient measure gives mass one to the image of the trace of `K`
  in the quotient of the Levi by its split center.

## Fields

Write `M` for `s.model`, `K_M` for `s.compact` and `i_M` for the inherited
maximal split torus `semistandardLeviSplitTorus p M.represents`.

| Field | Value |
| --- | --- |
| `model`, `torus`, `iM`, `nuM`, `generic` | `M`, the torus `S` of `G`, `i_M` (maximal by `isMaximalSplitTorus_semistandardLeviSplitTorus`), `ν`, `s.generic` |
| `compact`, `compact_isCompact`, `iwasawa` | `K_M`, `s.isCompact`, `s.iwasawa` |
| `ambientHaar` | `RationalDynamicSource.ambientHaar K_M`, mass one on `K_M`; it is right invariant because `M` is unimodular |
| `squareIntegrableWeight` | `rationalXiSquareIntegrable_of_upperBound` on `M`, for the spherical function of `K_M` and the height of the restriction of `ρ` to `M`, with the special packet compact of `M` from `hasSpecialPacketCompact` |
| `xi`, `height` | `M.literalXi` at `K_M`, and the height of `ρ` at the image in `G(F)` |
| `radicalHaar` | `subgroupCompactOpenHaar K hK (radical p)`, the Haar measure of the unipotent radical giving mass one to its intersection with `K` |
| `constantTermData` | `constantTermData_restrictCharacter` for this measure |
| `constantTermEstimate`, `translations` | `LeviModel.constantTermEstimate_literalXi`, from `hG`, `hi`, `hν`, `s.generic`, `hρ` and `s.trace` |
| `conjugationModulus` | `RationalSemistandardParabolicLift.sourceRadicalConjugation K hK` |
| `splitCenterTorus`, `splitCenterInclusion`, `splitComponent` | for each semistandard index `q` of `M`, a split component of the chosen Levi model of `q`, chosen by `exists_isSplitComponent` |
| `quotientHaar` | `(chosenLeviModel q).sourceQuotientHaar (b q) K_M`, mass one on the image of the trace of `K_M` in the quotient by the chosen split center |
| `compactData` | `CompactData.atMinimalIwasawa` at `K_M` |
| `normalization` | `rationalSemistandardModularNormalization` |
| `tempered` | `temperedInductionAt` at `K_M` and the restriction of `ρ` |
| `coverage` | `RationalSemistandardParabolicLift.sourceNestedFourierCoverage`, from `hd`, `hμ`, `s.trace`, `hSpecial`, `s.special` and `hρ` |

So the spherical function, the Haar measure, the compact pictures and the
quotient measures on `M` are those of the trace `K_M` of `K`, and the height
on `M` is that of the restriction of `ρ`. The field `tempered` says: for
every semistandard index `q` of `M` and every irreducible admissible complex
representation `A` of the Levi of `q` that is square-integrable modulo the
chosen split center of that Levi for the quotient Haar measure
`quotientHaar q`, the normalized induction of `A` to `M` has tempered
coefficients for the spherical function of `K_M` and the height of the
restriction of `ρ` (III.2.3). The field `coverage` is the comparison of each
Fourier component of `M` with the corresponding ambient component at the
common compact (VII.1.2 on both models), as used in VIII.2.1.

## Use

The constructor is defined at every semistandard index `p`, proper or not.
Its consumer `RationalSemistandardLeviFourierData.fourier_constantTerm_eq_zero`
(module `RationalSemistandardFourierDetection`) assumes in addition that `p`
is proper (`hp : p.IsProper`), together with the ambient inputs of the Fourier
transform of `G`: `hG`, `hi`, `hν`, a square-integrable weight `hsw` for the
ambient Haar measure, the modular normalizations `hdelta` and the ambient
temperedness `hT`. Under these hypotheses it states: for every `f` in the
Schwartz space of `G` and every translating pair `g = (g₁, g₂)`, if the
ambient proper Fourier truncation of `f` (the Fourier family of `f` with its
components set to zero at the indices whose parabolic subgroup is all of `G`,
`rationalSemistandardProperFourier`) vanishes, then the full Fourier family
on `M` of the constant term `f^{(P)}(g₁, g₂)` (`c.fourier (c.constantTerm f g)`)
vanishes.

When `K` is the compact of a special vertex
(`WeakExpansion.IsSpecialVertexCompact ν hi K`),
`semistandardLeviCompactTrace` (module `RationalSpecialPacketCompact`) gives
a compact trace `s` for every semistandard index `p`, so this constructor
applies at every `p` once the remaining arguments above are supplied, and the
vanishing statement applies at every proper `p`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed pp. 238–242: the special maximal compact subgroup `K`, its
  traces on Levi subgroups and the Haar measures normalized by them.
- Lemme II.1.5, printed p. 252: the integrability that gives the
  square-integrable weight; Proposition II.4.5, printed p. 262, with the
  remark on p. 263 for semistandard `P`: the estimate of the constant term.
- Lemme III.2.3, printed pp. 266–267: temperedness of normalized induction.
- III.6, printed pp. 271–272: the constant term of a Schwartz function.
- Lemme VIII.2.1 and the equalities after it, printed pp. 321–322: the
  Fourier transforms of the constant terms on the proper Levi subgroups.
