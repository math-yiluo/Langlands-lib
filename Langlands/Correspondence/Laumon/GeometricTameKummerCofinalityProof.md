# Geometric tame Kummer cofinality on the punctured line

Module `Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof`, namespace
`Langlands.Henniart.Laumon`.

`geometricTameKummerCofinality` has type `GeometricTameKummerCofinalityStatement.{u}` (module
`Langlands.Correspondence.Laumon.TameCovers`). For every algebraically closed field `κ : Type u`,
of any characteristic:

1. for every `n ≥ 1` with `ringChar κ ∤ n`, the Kummer cover `gmKummerCover κ n hn` (`u ^ n = x`)
   of `𝔾_m = gmOpen κ` is connected and tame at `0` and at `∞` (`IsTameCoverAt`);
2. every connected finite étale cover `E` of `𝔾_m` tame at `0` and at `∞` is isomorphic to
   `gmKummerCover κ n hn` for some such `n`.

In characteristic zero `ringChar κ = 0` divides no `n ≥ 1`, so all `n ≥ 1` occur.

## Proof

The theorem is `geometricTameKummerCofinality_of_split hpow htriv` (module
`Langlands.Correspondence.Laumon.TameKummerReduction`) applied to proofs of its two hypotheses.
That reduction proves part 1 itself (`isConnected_gmKummerCover`, `isTameCoverAt_gmKummerCover`)
and derives part 2 from the hypotheses as follows: for `N` given by `hpow`, a connected
component `P` of the pullback `gmPowPullback κ N E` of `E` along `y ↦ y ^ N` is split at both
ends, hence maps isomorphically to `𝔾_m` by `htriv`; this gives a morphism from the Kummer cover
`gmKummerCover κ N hN` to `E`, and a connected cover receiving a morphism from a Kummer cover is
the Kummer cover of a divisor of `N` (`exists_dvd_iso_gmKummerCover_of_hom`). The page of
`TameKummerReduction` has the details.

The two hypotheses are stated with `IsSplitCoverAt κ e E` (module
`Langlands.Correspondence.Laumon.SplitCovers`): every point of the fibre of `E` at the geometric
end point `gmEndPoint κ e` has its values on `Γ(E)` in the image of the end field `endField κ`.

### `hpow`: tame covers split after a power pullback

`exists_isSplitCoverAt_gmPowPullback`: for a finite étale cover `E` of `𝔾_m` tame at `0` and at
`∞` there is `N ≥ 1` with `ringChar κ ∤ N` such that `gmPowPullback κ N E` is split at `0` and at
`∞`.

Proof. `exists_pow_forall_fiber_mem_range` (module `Langlands.Correspondence.Laumon.TamePowerSplit`)
gives `N` such that, for `e ∈ {0, ∞}`, every point of `E` over `gmEndPoint κ e ≫ gmPowMap κ N`
has its values in the image of the end field. This is the hypothesis of
`isSplitCoverAt_gmPowPullback` (module `TameKummerReduction`), which concludes that the pullback
is split at `e`. The page of `TamePowerSplit` explains the first step: by tameness the values at
the points over an end lie in a radical extension `F(ϖ)`, `ϖ ^ M = t`, of the end field `F`, and
the power map with `M ∣ N` sends `F(ϖ)` into `F`.

### `htriv`: connected covers split at both ends are trivial

`isIso_of_isSplitCoverAt κ P hP h0 hinf` (module `Langlands.Correspondence.Laumon.SplitCoverTrivial`):
for a connected finite étale cover `P` of `𝔾_m` split at `0` and at `∞`, the structure morphism
`P.obj.hom` is an isomorphism. Its proof takes the normalization `Y` of `ℙ¹` in `P`, shows that
every closed point of `Y` has ramification index `1` (over `𝔾_m` since `P` is étale, over `0` and
`∞` by splitness), and concludes `[κ(Y) : κ(ℙ¹)] = 1` from the Riemann–Hurwitz formula
`curveRiemannHurwitzDifferent` (module `Langlands.Correspondence.Laumon.CurveRiemannHurwitzProof`)
and the genus `0` of `ℙ¹`. The page of `SplitCoverTrivial` has the details.

## Sources and route

The statement formalizes the identification of the tame geometric fundamental group of `𝔾_m`
with the limit of the groups of roots of unity through the Kummer covers, as used by Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*,
Publ. Math. IHÉS 65 (1987), Remarque (1.1.3.7), p. 140, and Lemme (2.2.2.1), p. 157, and by
Katz, *Local-to-global extensions of representations of fundamental groups*, Ann. Inst.
Fourier 36(4) (1986), (1.1.1), p. 71, and (1.3.2), p. 75; these are the citations of
`GeometricTameKummerCofinalityStatement`, and the page of `TameCovers` discusses them.

The implemented proof is the classical argument by Abhyankar's lemma (a Kummer pullback removes
tame ramification) followed by the triviality of connected covers of `ℙ¹` unramified everywhere,
over an algebraically closed field, which is deduced from the Riemann–Hurwitz formula. It is not
taken from a single published text. It differs from the route sketched in the page of
`TameCovers` (Riemann–Hurwitz for the normalization of the cover itself, then a function with
divisor `[0] − [∞]` from Riemann–Roch in genus zero): here Riemann–Hurwitz is applied only to
covers with all ramification indices `1`, and no Riemann–Roch argument is needed.

## Axioms

`#print axioms Langlands.Henniart.Laumon.geometricTameKummerCofinality` reports `propext`,
`Classical.choice` and `Quot.sound`.
