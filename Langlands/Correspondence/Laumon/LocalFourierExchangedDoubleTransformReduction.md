# Reduction of the exchanged double transform to the first transform at the origin

Module `Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformReduction`, namespace
`Langlands.Henniart.Laumon`.

`LocalFourierExchangedDoubleTransformStatement` (module
`LocalFourierExchangedCompositionReduction`) is steps 1–3 and 5 of the exchanged analogue of
Laumon's (2.5.6), printed p. 169. Fix a finite field `k`, a prime `ℓ ≠ char k`, a nontrivial
additive character `ψ` and a compatible system `S`. The statement asks for a functor `Can` from
lisse sheaves on the punctured trait `η_∞'` to lisse sheaves on `𝔾_m = A - {0}`, with
`Can ⋙ gmEndRestriction k ℓ .dualInfinity ≅ 𝟭 _`. For every lisse lift `G` of `F^(∞',0)` (the
phase `.infinityZero`) on the inputs with all slopes `< 1`, the functor
`W ↦ 𝓗⁻¹(𝓕ψ(𝓕ψ(j_!Can(W)[1])))|η_∞'` must lift `F^(0,∞')` (the phase `.zeroInfinity`) on the
inputs `G(W)`. Here `𝓕ψ` is `boundedConstructibleArithmeticFourier k ℓ ψ` on the line
`fourierLine k`, and the restriction is to the punctured trait at infinity of that line, as the
end `.dualInfinity`.

The argument uses three properties of the first transform `M_F = 𝓕ψ(j_!F[1])` of a lisse sheaf
`F` on `𝔾_m`, taken from Laumon's (2.3) and (2.5.5). This module states two of them: the vanishing
cycles at the origin and the tameness at infinity. The third, lissity on `𝔾_m`, is part of
`FourierZeroExtensionRanksStatement` (module `FourierRanks`). The module proves that these three
statements, together with `LocalFourierOriginPhaseLiftStatement` (module
`LocalFourierOriginPhaseLift`), imply `LocalFourierExchangedDoubleTransformStatement`. It does
not prove its four premises.

## Laumon's argument with the lines exchanged

Let `W` be a lisse sheaf on `η_∞'` with all slopes `< 1`. Let `F` be its canonical extension to
`𝔾_m` (Théorème (2.2.2.2), printed p. 157), tame at the origin, with `F|η_∞' ≅ W`. Let `M` be the
transform of `j_!F[1]`, a perverse complex on the other line.

1. By (2.3.2), printed pp. 159–160 (the triangle of SGA 7 XIII (1.4.2.2)), the restriction of `M`
   to the henselian trait `T₀` at the origin sits in a triangle whose first term is the pullback
   of the closed fibre and whose third term is the extension by zero of the vanishing cycles. By
   Proposition (2.3.2.1) (iii) and Lemme (2.4.2.1) (ii), printed p. 162, the vanishing cycles
   `R⁻¹Φ` of `M` at the origin compute `F^(∞',0)(F|η_∞')`, functorially in `F`.
2. By Corollaire (2.3.1.3) (i), printed p. 159, `M` is lisse on `𝔾_m` because the slopes of
   `F|η_∞'` are `< 1`; Corollaire (2.3.1.3) (i) says that the open of lissity of the transform is
   `A - {0}` when `F|η_∞'` is nonzero with slopes `< 1`. By (2.5.5), printed pp. 168–169, the restriction `𝓗⁻¹(M)|η_∞` is tame. It
   is the sum of `F^(0,∞)` of the tame restriction `F|η₀`, tame by (2.5.3), and `F^(∞',∞)(W)`,
   zero by (2.5.4) (Proposition (2.3.3.1) (iii), Lemme (2.4.2.1) (ii) and (iii)).
3. For `M` perverse, lisse on `𝔾_m` and tame at `∞`, the restriction of its transform to `η_∞'`
   is `F^(0,∞')` of its vanishing cycles at the origin (Proposition (2.3.3.1), Lemme (2.4.2.1) (i)
   and (iii), (2.5.3)). This is `LocalFourierOriginPhaseLiftStatement`.

Combining 1 and 3, the double transform restricted to `η_∞'` is `F^(0,∞')(F^(∞',0)(W))`,
naturally in `W`.

## Definitions and statements

All statements quantify over finite fields `k` in universe `u`, primes `ℓ ≠ char k` and nontrivial
characters `ψ : AddChar k (PadicAlgCl ℓ)`.

- `gmFourierZeroExtendedShift k ℓ ψ`: the functor `F ↦ 𝓕ψ(j_!F[1])` from lisse sheaves on
  `gmOpen k` to bounded constructible complexes on `fourierLine k`. It is `zeroExtensionFunctor`
  followed by the shift by `1` and by `boundedConstructibleArithmeticFourier k ℓ ψ`. Its value at
  `F` is the transform of `zeroExtendedShift k ℓ F`.
- `FourierZeroExtendedShiftOriginCyclesStatement` (step 1). For every compatible system `S` there
  are a functor `Y` from lisse sheaves on `𝔾_m` to lisse sheaves on the punctured trait `η₀` and a
  natural map
  `q : gmFourierZeroExtendedShift k ℓ ψ ⋙ originTraitShiftedRestriction k ℓ ⟶
  Y ⋙ originZeroExtensionInput k ℓ`,
  that is `q F : 𝓕ψ(j_!F[1])|_{T₀}[-1] ⟶ j₀! Y(F)`, such that:
  - `Y` lifts `.infinityZero` on the inputs `gmEndRestriction k ℓ .dualInfinity`, i.e.
    `F ↦ F|η_∞'`, for `S` (`IsLocalFourierLisseLift`);
  - for every `F` there are a complex `P` on `Spec k` and a distinguished triangle
    `Lb^* P ⟶ 𝓕ψ(j_!F[1])|_{T₀}[-1] ⟶ j₀! Y(F) ⟶ (Lb^* P)[1]` with second arrow `q F`. Here
    `b = endTraitBase k : T₀ ⟶ Spec k`.

  In Laumon's argument `q` is the quotient map of the specialization triangle shifted by `[-1]`,
  `P` is the shifted closed fibre, and `Y(F)` is the vanishing cycles `R⁻¹Φ` at the origin. The
  specialization triangle on the trait at the origin, with its naturality, is stated in
  `TraitSpecializationTriangleStatement` (module `TraitSpecialization`). The form of its generic
  cone for perverse complexes is stated in `CurvePerverseOriginGenericConeStatement` (module
  `LocalFourierOriginPhaseInputs`). The present statement adds the identification of the
  vanishing cycles with `F^(∞',0)` as a natural lisse lift. Proposition (2.3.2.1) (iii) and Lemme
  (2.4.2.1) (ii) apply to the perverse sheaf `j_!F[1]` for every lisse `F` on `𝔾_m`, so the
  statement imposes no slope or tameness hypothesis.
- `isAdicLisseSheaf_gmFourierZeroExtendedShift` (step 2, lissity; a theorem). Assume
  `FourierZeroExtensionRanksStatement`, `ψ ≠ 1`, and that all slopes of `F|η_∞'` are `< 1`
  (`endLisseSlopesLessThanOne`). Then for every `n` the restriction to `gmOpen k` of the
  cohomology sheaf `curveCohomologySheaf ℓ _ (𝓕ψ(j_!F[1])) n` is lisse (`IsAdicLisseSheaf`).
  `FourierZeroExtensionRanksStatement` (Laumon's Corollaire (2.3.1.3) for `j_!F[1]`) concludes
  that `𝓕ψ(j_!F[1])[-1]` is lisse on `𝔾_m` when the local monodromy
  `infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)` of `𝓗⁻¹(j_!F[1])` at `∞` has no slope
  `≥ 1`. The proof checks this hypothesis. The ends `.infinity` and `.dualInfinity` both have
  coordinate exponent `-1` (`FourierEnd.coordinateExponent`), so the restrictions of `F` to the
  two punctured traits at infinity coincide. That monodromy is isomorphic to the completed
  monodromy of `F|η_∞'` (`nonempty_infinityMonodromy_iso` with `zeroExtensionPullback`), and
  isomorphic representations have the same vanishing slope summands
  (`slopeSummand_eq_bot_iff_of_iso`). The slope dimensions of `F|η_∞'` vanish from `1` on by
  `endLisseSlopesLessThanOne_iff`. The cohomology sheaf of `𝓕ψ(j_!F[1])` in degree `n` is that
  of `𝓕ψ(j_!F[1])[-1]` in degree `n + 1` (`curveCohomologySheafShiftIso`).
- `FourierZeroExtendedShiftTameStatement` (step 2, tameness). If `F` is tame at the origin
  (`IsTameLisseAt k ℓ .dualZero F`) and all slopes of `F|η_∞'` are `< 1`, then
  `𝓗⁻¹(𝓕ψ(j_!F[1]))|η_∞`, i.e. `lineEndCohomologyFunctor k ℓ .infinity (-1)` of the transform, is
  tame (`IsTameEndLisse`). This is the tameness asserted in the second paragraph of (2.5.5), with
  the two lines exchanged.
- `LocalFourierExchangedDoubleTransformReduction`: the implication
  `LocalFourierOriginPhaseLiftStatement.{u, u + 2, u + 1} →
  FourierZeroExtendedShiftOriginCyclesStatement.{u} → FourierZeroExtensionRanksStatement.{u} →
  FourierZeroExtendedShiftTameStatement.{u} → LocalFourierExchangedDoubleTransformStatement.{u}`.
  The universes `u + 2` and `u + 1` are those of the objects and morphisms of
  `LocalFourierSlopeLisse k ℓ`, the category to which `LocalFourierOriginPhaseLiftStatement` is
  applied.

The labels follow `LocalFourierOriginPhaseLiftStatement`: the inputs of the first transform are
at `.dualInfinity`, its vanishing cycles at `.zero`, its tameness at `.infinity`, and the output
of the second transform at `.dualInfinity`.

## Proof

`localFourierExchangedDoubleTransformReduction` proves the reduction. Fix `k`, `ℓ`, `ψ ≠ 1` and
`S`, and let `ι` be the inclusion of `LocalFourierSlopeLisse k ℓ` into the lisse sheaves on
`η_∞'`.

1. `exists_canonicalExtensionFunctor k ℓ .dualInfinity` (module `CanonicalExtensionFunctor`)
   gives `Can` with `e : Can ⋙ gmEndRestriction k ℓ .dualInfinity ≅ 𝟭 _` and every `Can.obj W`
   tame at `.dualInfinity.opposite = .dualZero`. This `Can` is the functor of the target.
2. Let `G` lift `.infinityZero` on the inputs `ι`. The origin-cycles statement gives `Y`, `q`, the
   lift `hY` and the triangles.
3. Slopes. For `W` with slopes `< 1`, `e.app W` is an isomorphism `Can(W)|η_∞' ≅ W`, so the slope
   dimensions agree (`endSlopeDim_of_equiv` with `fieldMonodromyEquivOfIso`). By
   `endLisseSlopesLessThanOne_iff`, `Can(W)|η_∞'` has slopes `< 1`.
4. `hY.comp (ι ⋙ Can)` (`IsLocalFourierLisseLift.comp`, module
   `LocalFourierLisseLiftProperties`) lifts `.infinityZero` with output `(ι ⋙ Can) ⋙ Y` on the
   inputs `(ι ⋙ Can) ⋙ gmEndRestriction k ℓ .dualInfinity`. These inputs are isomorphic to `ι` by
   the associator, `e` and the right unitor. `IsLocalFourierLisseLift.ofInputIso` (module
   `LocalFourierLisseLiftInputs`) moves the lift to the inputs `ι`.
   `nonempty_iso_of_isLocalFourierLisseLift` (module `LocalFourierLisseLift`) then gives
   `β : (ι ⋙ Can) ⋙ Y ≅ G`.
5. Apply `LocalFourierOriginPhaseLiftStatement` with `C = LocalFourierSlopeLisse k ℓ`,
   `K = (ι ⋙ Can) ⋙ gmFourierZeroExtendedShift k ℓ ψ`, `V = (ι ⋙ Can) ⋙ Y` and `q` whiskered by
   `ι ⋙ Can`. Its hypotheses hold for every `W`:
   - perversity: `isCurvePerverse_fourier_zeroExtendedShift` with `zeroExtensionPerverse`
     (modules `FourierZeroExtensionReductionProof` and `ZeroExtensionPerverseProof`);
   - lissity on `𝔾_m`: `isAdicLisseSheaf_gmFourierZeroExtendedShift` at `Can(W)`, using step 3;
   - tameness at `∞`: the tameness statement at `Can(W)`, using steps 1 and 3;
   - the triangles: those of the origin-cycles statement at `Can(W)`.

   This gives a lift of `.zeroInfinity` with output the double transform on the inputs
   `(ι ⋙ Can) ⋙ Y`. `IsLocalFourierLisseLift.ofInputIso` along `β` moves it to the inputs `G`.
   The output functor is definitionally the one of the target.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987):
  - (2.5.6), printed p. 169: the construction of the composition isomorphisms; this module follows
    its analogue for slopes `< 1`, with the lines exchanged;
  - Théorème (2.2.2.2), printed p. 157 (canonical extension);
  - Corollaire (2.3.1.3) (i), printed p. 159;
  - (2.3.2) and Proposition (2.3.2.1) (iii), printed pp. 159–160;
  - Lemme (2.4.2.1) (ii), printed p. 162;
  - (2.5.5), printed pp. 168–169, which cites Proposition (2.3.3.1) (iii), printed p. 161, Lemme
    (2.4.2.1) (ii) and (iii), (2.5.3) and (2.5.4), printed pp. 165–168.
- SGA 7 XIII (1.4.2.2), cited by Laumon in (2.3.2) for the specialization triangle.
