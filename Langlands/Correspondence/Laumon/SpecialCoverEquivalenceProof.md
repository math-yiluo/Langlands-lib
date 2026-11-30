# Special covers and covers of the punctured henselian end

Module `Langlands.Correspondence.Laumon.SpecialCoverEquivalenceProof`, namespace
`Langlands.Henniart.Laumon`.

`specialCoverEquivalence` has type `SpecialCoverEquivalenceStatement.{u}` (module
`Langlands.Correspondence.Laumon.SpecialCovers`). For every finite field `k : Type u` and every
end `e : FourierEnd` (`0` or `∞` on the line, or `0′` or `∞′` on its dual):

1. **Full faithfulness.** For finite étale covers `E`, `E'` of `𝔾_m = gmOpen k` that are special
   relative to `e`, the map `φ ↦ (Scheme.FiniteEtale.pullback (puncturedEndToGm k e)).map φ` from
   morphisms `E ⟶ E'` to morphisms between the pullbacks to the punctured end trait
   `puncturedEnd k e` is bijective.
2. **Essential surjectivity.** Every finite étale cover `D` of `puncturedEnd k e` is isomorphic to
   the pullback along `puncturedEndToGm k e` of a finite étale cover of `𝔾_m` that is special
   relative to `e`.

Here `specialCover k e E` means that `E` is tame at the opposite end `e.opposite`
(`IsTameCoverAt`) and that the geometric monodromy group of `E` at the point `gmEndPoint k e`
(`gmGeometricMonodromyGroup`) has at most one Sylow `p`-subgroup, `p = ringChar k`.

## Proof

The theorem is the reduction `specialCoverEquivalence_of_cofinality_of_galoisLift` (module
`Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction`), of type
`SpecialCoverEquivalenceReduction.{u}`, that is
`GeometricTameKummerCofinalityStatement.{u} → LaurentKummerGaloisLiftStatement.{u} →
SpecialCoverEquivalenceStatement.{u}`, applied to the proofs of its two hypotheses in the Library:

- `geometricTameKummerCofinality : GeometricTameKummerCofinalityStatement.{u}` (module
  `Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof`): over an algebraically
  closed field, the Kummer covers of `𝔾_m` of exponent prime to the characteristic are connected
  and tame at `0` and at `∞`, and every connected finite étale cover of `𝔾_m` tame at `0` and at
  `∞` is isomorphic to one of them;
- `laurentKummerGaloisLift : LaurentKummerGaloisLiftStatement.{u}` (module
  `Langlands.Correspondence.Laumon.LaurentKummerGaloisLiftProof`): for a finite separable
  extension `k'` of a field `k` and `n ≥ 1` not zero in `k'`, an automorphism of the algebraic
  closure of `endGenericClosure k` fixing the end field and the elements sent to the constants of
  `k'` and to the variable `u` of `k'((u))` by a homomorphism `ψ` extending
  `endKummerMap k k' n` lifts, through `ψ`, to an automorphism of the algebraic closure of
  `k'((u))` fixing `k'((u))`.

The reduction proceeds as follows (the page of `SpecialCoverEquivalenceReduction` has the
details). From the cofinality statement it obtains the tame comparison
`TamePuncturedLineEquivalenceStatement` by
`tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia` with
`localTameInertiaQuotient`. From the tame comparison and the lifting statement it obtains the
comparison above a tame level, `WildLevelComparisonStatement`, by
`wildLevelComparison_of_tame_of_galoisLift`. The two comparisons give the statement on monodromy
`SpecialCoverMonodromyStatement` by `specialCoverMonodromy_of_wildLevelComparison` (module
`Langlands.Correspondence.Laumon.WildLevelComparison`), and that statement gives
`SpecialCoverEquivalenceStatement` by `specialCoverEquivalence_of_monodromy` (module
`Langlands.Correspondence.Laumon.SpecialCoverMonodromy`).

## Sources and route

The statement is Katz, *Local-to-global extensions of representations of fundamental groups*,
Ann. Inst. Fourier 36(4) (1986), Main Theorem (1.4.1), p. 76, in the henselian form of Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*,
Publ. Math. IHÉS 65 (1987), (2.2.2), p. 156; the page of `SpecialCovers` discusses the
citations. Like Katz's proof, pp. 77–79, the implemented route passes to the composite of an
`n`-th power map and a finite extension of constants and uses there Katz's Proposition (1.4.2)
on covers with `p`-group monodromy. Unlike it, it does not use descent along
`μ_N(K') ⋊ Gal(K'/K)`; it works with fundamental groups and composite covers instead, as the
page of `SpecialCoverEquivalenceReduction` explains.

## Axioms

`#print axioms Langlands.Henniart.Laumon.specialCoverEquivalence` reports `propext`,
`Classical.choice` and `Quot.sound`.
