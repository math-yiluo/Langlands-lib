# Local terms of an extension by zero from the well-definedness of the local terms

The module `Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsReduction`, namespace
`Langlands.Henniart.Laumon`, proves the proposition `ZeroExtensionLocalTermsReductionStatement` of
`Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsReductionStatement`: `LocalTermsStatement`
implies `ZeroExtensionLocalTermsStatement` (both of `Langlands.Correspondence.Laumon.EulerPoincare`).

- `zeroExtensionLocalTermsStatement_of_localTermsStatement :
  LocalTermsStatement.{u} → ZeroExtensionLocalTermsStatement.{u}`;
- `zeroExtensionLocalTermsReduction : ZeroExtensionLocalTermsReductionStatement.{u}`, the same
  theorem stated through the proposition.

The premise `LocalTermsStatement` is not proved in this module. `#print axioms` of
`zeroExtensionLocalTermsReduction` lists `propext`, `Classical.choice` and `Quot.sound` only.

It imports `Langlands.MathlibBase`, the statement module, and the four modules
`Langlands.Correspondence.Laumon.PointSwanInvariance`,
`Langlands.Correspondence.Laumon.CohomologySheafRestriction`,
`Langlands.Correspondence.Laumon.ZeroExtensionWeilStalk` and
`Langlands.Correspondence.Laumon.CompactSupportOpenImmersion`, which contain the facts about
extensions by zero used below, unconditionally.

## The setting

`X` is a smooth integral curve, separated and of finite type, over a finite field `k` with
`char k ≠ ℓ`; `U` is a nonempty open with inclusion `j`, `F` a lisse sheaf on `U`, and `j_!F` is
`zeroExtendedLisse k ℓ X U F`, the extension by zero of `F` placed in degree `0`. The claims are
`r(j_!F) = rank F`; at a closed point `z ∈ U`, `r_z(j_!F) = rank F`, `s_z(j_!F) = 0` and
`a_z(j_!F) = 0`; at a closed point `z ∉ U`, `r_z(j_!F) = 0`, `s_z(j_!F) = sw_z(F)` and
`a_z(j_!F) = rank F + sw_z(F)`; and `χ_c(X_k̄, j_!F) = χ_c(U_k̄, F)`.

## Proof

Apply `LocalTermsStatement` to `X` and to the complex `j_!F`, and keep two of its clauses:

- (`hSwan`) for each `n` and each nonempty open on which `𝓗ⁿ(j_!F)` is lisse, the Swan term
  `sheafSwan` of `𝓗ⁿ(j_!F)` at every point is `lissePointSwan` of its restriction;
- (`hOpen`) on a nonempty open on which all `𝓗ⁿ(j_!F)` are lisse, `r_z(j_!F) = r(j_!F)` and
  `s_z(j_!F) = 0` at the closed points of the open.

By `isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction`
(`CohomologySheafRestriction`), every `j^*𝓗ⁿ(j_!F)` is lisse, so both clauses apply with the
open `U`.

1. *Generic rank.* `genericRank_zeroExtendedLisse` (`CohomologySheafRestriction`):
   `r(j_!F) = rank F`.
2. *Points of `U`.* `hOpen` with the open `U` gives `r_z(j_!F) = r(j_!F) = rank F` and
   `s_z(j_!F) = 0`; then `a_z(j_!F) = r(j_!F) + s_z(j_!F) − r_z(j_!F) = 0` by the definition
   `totalConductor`.
3. *Points off `U`.* `stalkRank_openImmersionLowerShriek_eq_zero` (`ZeroExtensionWeilStalk`)
   gives `r_z(j_!F) = 0`. The Swan term `s_z(j_!F) = Σᶠ_n (−1)ⁿ sheafSwan(𝓗ⁿ(j_!F), z)`
   (`localSwanTerm`) has only the term `n = 0`: by `hSwan` with the open `U`, each term is
   `lissePointSwan` of `j^*𝓗ⁿ(j_!F)`, which for `n ≠ 0` is a zero sheaf
   (`isZero_zeroExtendedLisseCohomology_restriction`), with Swan conductor `0`
   (`lissePointSwan_eq_zero`, `PointSwanInvariance`). For `n = 0`, `j^*𝓗⁰(j_!F) ≅ F` as lisse
   sheaves (`zeroExtendedLisseCohomologyZeroLisseIso`), so its Swan conductor is `sw_z(F)`
   (`lissePointSwan_eq_of_iso`). Hence `s_z(j_!F) = sw_z(F)`, and
   `a_z(j_!F) = rank F + sw_z(F) − 0`.
4. *Euler characteristic.* `compactEulerCharacteristic_openImmersionLowerShriek`
   (`CompactSupportOpenImmersion`) for the open immersion `U → X`, which is quasi-compact
   (`quasiCompact_openOverHom_left`, `ZeroExtensionWeilStalk`), gives
   `χ_c(X_k̄, j_!F) = χ_c(U_k̄, F)`.

Steps 1, 4 and the stalk-rank part of 3 use nothing from `LocalTermsStatement`.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, literature id `laumon-1987-fourier-weil`: (2.2.1),
p. 155, defines `r(F)`, `r_x(F)`, `s_x(F)` and `a_x(F) = r(F) + s_x(F) − r_x(F)` and extends them
to complexes by additivity; Théorème (2.2.1.2), p. 156, the Grothendieck–Ogg–Shafarevich formula,
whose sum for `j_!F` runs over the points off `U` with the values computed here. Laumon does not
write out the values for `j_!F`; they are the definitions evaluated on `j_!F`.
