# VIII.1 (3) at the source compact from the wave-packet inputs and the transports

This module states formula (3) of Waldspurger (2003), VIII.1, the pointwise
inversion of a Schwartz function by the characters of the induced discrete
series, for the Library's actual objects at the normalization of the source,
and the implication that derives it from the four wave-packet inputs of
`RationalSourceSynthesisInputs` and the three transports of
`RationalSourceAssociationTransport`. It states both and proves neither.

Both declarations are in the namespace `Langlands.HarishChandraSchwartz`, as
are `RationalSourceSynthesisInputsStatement`,
`RationalSourceAssociationTransportStatement`,
`RationalSourceSynthesisSurjectivityReductionStatement`,
`WeakExpansion.IsSpecialVertexCompact`, `rationalXi`,
`RationalSchwartzSpace`, `rationalHeightSubgroup` and
`SquareIntegrableWeight`. On this page, `FourierInversion.`,
`WavePacketPairing.`, `WeylSectionComparisonData`, `chosenLeviModel` and
`LeviModel.sourceQuotientHaar` are relative to
`Langlands.HarishChandraSchwartz.RationalSemistandard`;
`RationalDynamicSource.ambientHaar` and
`WaldspurgerSourceNormalization.IsSourceCompactAt` to `Langlands.Plancherel`;
`SpecialCompactProperties` is
`Langlands.BruhatTits.SpecialCompact.SpecialCompactProperties` and
`standardParabolicPoints` is `Langlands.GroupScheme.standardParabolicPoints`.

## The statement of VIII.1 (3)

`RationalSourceCharacterInversionStatement` quantifies over a nonarchimedean
local field `F` of any characteristic, an affine group scheme `G` locally of
finite type over `F` that is connected reductive (`hG`), a maximal split
torus `i : S ⟶ G` (`hi`), a generic cocharacter `ν` (`hν`), and

- an open subgroup `K` of `G(F)` that is compact (`hK`), forms an Iwasawa
  pair with the minimal parabolic `standardParabolicPoints i ν ∅` (`hPK`),
  and satisfies `WeakExpansion.IsSpecialVertexCompact ν hi K`: there are a
  centralizer datum and apartment data for `i` satisfying the apartment
  axioms and with bounded open stabilizers, and a special vertex `x` of the
  apartment whose compact subgroup has `SpecialCompactProperties` for `i`
  and `ν` and equals `K` (Waldspurger I.1, printed p. 240);
- a matrix representation `ρ` of `G` that is a closed embedding
  (`IsClosedSubgroup ρ`), which gives the height of the Schwartz space
  `RationalSchwartzSpace hK hPK ρ`;
- for every semistandard index `p`, a split component `a p` of the chosen
  Levi model (with `IsAffine` on its torus and normal image of its rational
  points), the measurable and Borel structures on the quotient of the Levi
  by its split center, and a Haar measure `mu p` on that quotient that is
  invariant under inversion and equals
  `(chosenLeviModel p).sourceQuotientHaar (a p) K hK`, the Haar measure
  giving mass one to the image of `K ∩ M`;
- compact pictures `d p`;
- `hT`: for every semistandard index `p` and every irreducible admissible
  complex representation `A` of its Levi that is square-integrable modulo the
  split center for `mu p`, the normalized induction of `A` to `G` has
  tempered coefficients for the spherical function `rationalXi hK hPK` and
  the height of `ρ`;
- `hsw`: `SquareIntegrableWeight` for the Haar measure
  `RationalDynamicSource.ambientHaar K hK` of mass one on `K`, the same
  spherical function and the height of `ρ`;
- a Weyl section comparison `C : WeylSectionComparisonData a ha mu d hG`,
  finite index of every split valuation image (`hindex`), and packet data
  `Q t` for the presentations of `C`;
- the equalities `(d p).compact = K` for every `p` and `(Q t).compact = K`
  for every full index `t`.

It concludes `FourierInversion.CharacterInversionStatement` for these data,
with the ambient Haar measure `RationalDynamicSource.ambientHaar K hK` and
`K` as the compact of the coefficients: for every Schwartz function `f`,
every `g ∈ G(F)`, every set `R` of association representatives and every
selection of inducing objects, each orbit integrand
`μ(ω) d(ω) θ^G_ω(λ(g) ˇf)` is integrable, only finitely many association
classes have a nonzero term, and `f(g)` equals the sum over `R` of
`c(G|M)^-2 γ(G|M)^-1 |Stab(O,M)|^-1` times the orbit integral (module
`RationalSemistandardCharacterInversion`).

### Comparison with the Library's local statement

`FourierInversion.RationalLocalCharacterInversionStatement` concludes the
same `CharacterInversionStatement` with the same quantified data, except for
three hypotheses:

- the compact: there `K` satisfies
  `WaldspurgerSourceNormalization.IsSourceCompactAt i K` (`K` is a maximal
  compact open subgroup, and for some centralizer datum and apartment data
  Ω-compatible with it, `K` is the compact subgroup of a special vertex);
  here `K` satisfies
  `IsSpecialVertexCompact ν hi K` as described above;
- the height: there `ρ` is a closed embedding with
  `K ≤ rationalHeightSubgroup ρ` (`K` is integral for `ρ`, I.1, printed
  p. 242); here `ρ` is any closed embedding;
- the quotient measures: there each `mu p` satisfies
  `WavePacketPairing.SourceLeviQuotientHaar a mu p` (the image of `K ∩ M` in
  the quotient has measure one); here each `mu p` equals
  `sourceQuotientHaar (a p) K hK`, the Haar measure with that normalization.

## The reduction

`RationalSourceCharacterInversionReductionStatement` is the implication

```
RationalSourceSynthesisInputsStatement →
  RationalSourceAssociationTransportStatement →
    RationalSourceCharacterInversionStatement
```

The first hypothesis is the conjunction of the continuity of the wave-packet
map of Proposition VI.3.1, the integrability coming from Lemme VI.2.2, the
inverse identity of Théorème VII.2.5 and the orbit comparisons of Remarque
VIII.2.2, each at one special-vertex compact, the measures normalized by it,
and compact pictures and packet data that use it. The second is the
conjunction of the three one-orbit transports of Remarque VII.2.4 at the
same special-vertex compact and Levi Haar normalization: the normalized
comparison of sections along compact Weyl lifts preserves the coefficient
`E^G_P`, the density `μ` and the inverse-formal-degree pairing. The
transports take fewer inputs than the four wave-packet inputs. They take no
matrix height, which the continuity, integrability and inverse statements
take (the orbit-comparison statement takes none). They omit the finite-index
argument `hindex` and the instances `IsAffine (T p).X.left` and
`(rationalPoints.map (a p)).range.Normal`, which all four inputs take. Only
the pairing transport assumes inversion-invariant `mu p`, which all four
inputs assume.

The field universe `u` and the universe `uV` of the carriers of the
representations are independent.

## Origin

In the source, VIII.1 (3) is one of three equivalent forms of Théorème
VIII.1.1. By Théorème VII.2.5, surjectivity of `κ` is equivalent to the
finiteness (1) and the inversion formula (2); by Lemme VII.1.1 (iii) and
Remarque VII.2.4, (2) is equivalent to (3) (VIII.1, printed p. 320). The
Library states the surjectivity at the source data from the four inputs
(`RationalSourceSynthesisSurjectivityReductionStatement`) and derives (3)
from (1), (2) and the association formula of Remarque VII.2.4
(`FourierInversion.characterInversion_of_fourierInversion`). Remarque VII.2.4
rests on Lemme V.3.1 and Lemme V.2.1, which are the three transports. The
reduction combines these steps at one special-vertex compact; the source
does not state this implication separately.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup and the Haar
  measures normalized by it; printed p. 242: the height from an embedding
  into `GL_n` that maps `K` into `GL_n(O_F)`.
- Lemme V.2.1, printed p. 292, and Lemme V.3.1, printed p. 295: the
  invariance `μ(sω) = μ(ω)`, and the unitarity of the normalized operators
  `°c_{P'|P}(s, ω)` with `E^G_{P'}(°c_{P'|P}(s, ω) ψ) = E^G_P ψ`.
- Lemme VII.1.1 (iii), printed p. 314:
  `(E^G_P f̂(ω,P))(g) = d(ω) θ^G_ω(λ(g) ˇf)`.
- Remarque VII.2.4 and Théorème VII.2.5, printed p. 320.
- VIII.1, printed p. 320: Théorème VIII.1.1 and the assertions (1), (2),
  (3).
