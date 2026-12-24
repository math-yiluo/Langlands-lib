# Ngô's local pairs for the full-Levi Laurent families

`NgoFullLeviStatement` of
[UnitTransferAllMeasures](UnitTransferAllMeasures.md) asserts
that Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Théorème
1.12.7 (p. 25), stated as `Langlands.Ngo.NonstandardStatement` in
[FundamentalLemma](../../Ngo/Nonstandard/FundamentalLemma.md), gives the
Laurent identity `LaurentPairedInput M k` of
[FullLeviTransferAllMeasures](FullLeviTransferAllMeasures.md) at the full Levi
pair, for every choice of centralizer measures on the Laurent families. This
module splits that assertion into a geometric realization that does not
mention Ngô's theorem and a reduction. In
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures`, it states
`LaurentRealizationStatement` and `NgoFullLeviReductionStatement`. All
references here to `NgoFullLeviStatement` and `LaurentPairedInput` are to the
declarations of that namespace. The module does not prove either statement.

## The realization

`LaurentRealizationStatement` has the quantifiers of `NgoFullLeviStatement`
followed by those of `LaurentPairedInput`. They are an isogeny
`ψ : Isogeny A B` of based root data in universe zero, a common action `ρ` of a
finite group `Γ`, and a Levi pair `M` with `M.first = Set.univ` and
`M.second = Set.univ`. Then come a finite field `k` with
`GoodResidueCharacteristic ψ k`, an unramified quotient `π` of
`LaurentSeries k` onto `Γ`, and a real frame `e`. Last come induced diagrams
`A₁`, `A₂` of the trivial root inductions of the two Levi data and the
characteristic `p` of `LaurentSeries k`. As in `LaurentPairedInput`, it
assumes `ρ.GoodAt p`, that `p` does not divide `Nat.card Γ`, and
`InvariantFrame ρ.first e`.

It asserts that there are unramified stable Lie families `X` and `Y` of
[PairedLocal](../Weighted/PairedLocal.md) with `X.A = A₁` and `Y.A = A₂`.
These families must satisfy the following for all measure systems `mx` of `X`
and `ny` of `Y` (`StableLieFamily.MeasureSystem` and
`StableLieFamily.withMeasures` of
[PairedLocalMeasures](../Weighted/PairedLocalMeasures.md)). Let `b` and `c` be
integral regular parameters of the two families with
`PairedAt M (X.withMeasures mx) (Y.withMeasures ny) b c`. Then there are:

- a local pair `P : Langlands.Ngo.Nonstandard.LocalPair` of
  [LocalPair](../../Ngo/Nonstandard/LocalPair.md) in universe zero, for the
  same isogeny. Its finite field has as many elements as `k`, `P.A = A` and
  `P.B = B`, and `P.ψ` is `ψ` (a heterogeneous equality, since `P.ψ` has type
  `Isogeny P.A P.B`);
- Haar measures `dt` and `du` on the rational points of the cameral tori
  `P.J.group` and `P.K.group`, with the topologies and Borel structures of
  `MatchedLieIntegrals` in
  [MatchedLieIntegrals](../../Ngo/Nonstandard/MatchedLieIntegrals.md), that
  satisfy `CameralHaar P.ψ P.g P.J P.K dt du` of
  [CameralCharacters](../../Ngo/Nonstandard/CameralCharacters.md);
- a complex number `d` such that `(X.withMeasures mx).stable b` is
  `d * P.s.orbital dt` and `(Y.withMeasures ny).stable c` is
  `d * P.t.orbital du`.

The local pair, the two measures and `d` may depend on `mx`, `ny`, `b` and
`c`. The families do not: they are chosen before the measure systems, as in
`LaurentPairedInput`.

The common factor `d` is needed because the two sides are normalized
differently. The stable value of a family is built from
`weightedLieIntegral` of [HyperspecialUnit](../Weighted/HyperspecialUnit.md),
which multiplies the orbital integral by `lieDiscriminantFactor`. The integral
`ReductiveLieOrbit.orbital` of [LiePicard](../../Ngo/Nonstandard/LiePicard.md)
is `stableLieIntegral` of [LieOrbital](../../Ngo/LieOrbital.md), for the
mass-one measure `lieGroupHaar` on the integral points and the given measure
on the stabilizer, with no discriminant factor. The intended value of `d` is
the absolute discriminant factor of the parameters. It is the same for both
families, because the roots of the second group are the roots of the first
multiplied by `p`-units. The statement does not fix `d`. The choice `d = 0`
is possible only when both stable values vanish.

The intended construction follows the description of the Laurent realization
in [UnitTransferReductionByDiagram](UnitTransferReductionByDiagram.md). Take
`P.F` to be `LaurentSeries k`, and take the two families to be twists of the
constant split pinned groups over $k[[t]]$ by unramified torsors. The local
pair comes from these twists and from the parameters `b` and `c`. Its
cameral tori are the centralizers of the paired toral representatives given
by `PairedAt`, and `dt`, `du` are the centralizer measures of that witness
transported to them. Then `PairedHaar` gives `CameralHaar`. The stable values
are compared with Ngô's stable integrals of the integral Lie tests at the full
Levi pair, where the stable recursion has a single node.

## The reduction

`NgoFullLeviReductionStatement` asserts that `LaurentRealizationStatement`
implies `NgoFullLeviStatement`. The reason is as follows.
`Langlands.Ngo.NonstandardStatement` applies to every local pair, and through
`MatchedLieIntegrals` it gives `P.s.orbital dt = P.t.orbital du` for all Haar
measures related by `CameralHaar`. So the realization gives
`(X.withMeasures mx).stable b = (Y.withMeasures ny).stable c` at every paired
integral pair. The coefficient `ρ.coefficient M` of the full Levi pair is one,
so this is `PairedLocalIdentity M (X.withMeasures mx) (Y.withMeasures ny) p`
for all `mx` and `ny`, which is the last clause of
`PrescribedDiagrams.AllMeasures.LaurentPairedInput M k`. Taking for `mx` and `ny`
the measures of the families themselves would give the weaker own-measures
clause of `PrescribedDiagrams.LaurentPairedInput` in
[FullLeviTransferByDiagram](FullLeviTransferByDiagram.md). The statement here
concludes the all-measures form.

## Sources

Halleck-Dubé's Theorem 17.9 (p. 174) at the full Levi pair over $k((t))$,
expressed by `PairedLocalIdentity`, has coefficient one. Ngô's Théorème
1.12.7 (p. 25) gives the corresponding equal-characteristic identity of
integral Lie tests for matched centralizer measures. This is the Laurent
input for the change of characteristic toward Waldspurger, *L'endoscopie
tordue n'est pas si tordue*, §4.10 (p. 52), which §4.11 (f) requires for
specified groups over a local field of characteristic zero. That change of
characteristic is a separate step and is not part of these statements. Both
statements here are derived. They factor the step from Ngô's theorem to the
Laurent input through an explicit construction of local pairs, which Ngô does
not state.
