# The two-place character identity from the global comparison, as an implication (statement)

Module `Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentityReductionStatement`
contains one proposition definition and no proof:

- `Langlands.JacquetLanglands.DivisionTwoPlaceIdentityReductionStatement`, with universe
  parameters `u`, `uV`, `uW`.

The proposition is an implication between Library statements:

```
TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement →
  TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement →
  TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement →
  Automorphic.DivisionHeckeClass.DivisionAlgebraRelativeHeckeClassFinitenessStatement →
  Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement →
  DivisionTwoPlaceIdentityStatement.{u, uV, uW}
```

All names are in the namespace `Langlands`. The five hypotheses have no universe parameters.

## The hypotheses

1. `DivisionAlgebraCuspidalProductTraceComparisonStatement`: the trace identity of
   Deligne–Kazhdan–Vignéras, §B.1.a, between `G = GL_n` and the unit group `G' = Aˣ` of a central
   division algebra `A` of dimension `n²` over a number field `E`, division at two finite places
   `p₁ ≠ p₂` and split at every other place. For restricted tensor products `f`, `f'` of local
   test functions that match at `p₁`, `p₂` (regular support), agree through the charts elsewhere
   and are cuspidal at one further finite place, `tr R'(f') = c · tr R(f)` on `L²([G'])` and
   `L²([G])`, with a constant `c > 0` determined by a volume identity.
2. `GeneralLinearCuspidalTestSpectralExpansionStatement`: a family of irreducible closed invariant
   subspaces `P j` of the cuspidal `L²([GL_n])` such that `tr R(f)` is the sum of the traces of
   the compressions of `R(f)` to the `P j` when `f` is cuspidal at one finite place, and two
   members with the same spherical Hecke characters at almost all places are equal (strong
   multiplicity one).
3. `GroupSchemeL2ExactRestrictedTraceFactorizationStatement`: for a connected reductive group `G`
   over a number field, with compact open subgroups `U p` and Haar measures `μp p`, `μinf`, every
   irreducible closed invariant subspace of the canonical `L²([G])` has local factors with a
   restricted tensor product trace formula, whose constant `c > 0` is determined by a volume
   identity for `Measure.haar`.
4. `DivisionAlgebraRelativeHeckeClassFinitenessStatement`: let `T₀` be an infinite-dimensional
   irreducible closed invariant subspace of `L²([Aˣ])` and `P i` a Hilbert sum family of
   irreducible closed invariant subspaces. Only finitely many `P i` have the spherical Hecke
   characters of `T₀` at the finite places outside a finite set `Ω` (through matrix charts) and
   contain an isometric copy of an irreducible archimedean constituent of `T₀`
   (DKV, §B.1.d–e).
5. `GeneralLinearCanonicalCuspidalLocalGenericityStatement`: an irreducible admissible
   representation of `GL_n(E_p)` that maps equivariantly and nonzero into an irreducible
   summand of the cuspidal `L²([GL_n])` is generic for every nontrivial unitary additive
   character of `E_p`.

The pages of the five statements give their exact formulations and sources.

## The conclusion

`DivisionTwoPlaceIdentityStatement.{u, uV, uW}`: for a nonarchimedean local field `F` of
characteristic zero, a central division algebra `D` over `F` of dimension `n²`, and an
irreducible admissible representation `B` of `Dˣ` whose central character is unitary, there are a
second such pair `F₂`, `D₂`, irreducible square-integrable representations `π₁` of `GL_n(F)` and
`π₂` of `GL_n(F₂)`, and finite families of irreducible representations of `Dˣ` and `D₂ˣ` with
positive multiplicities, one term being `B ⊗ 1`, whose characters satisfy the identity
`Θ_{π₁}(x) Θ_{π₂}(y) = ∑ q, Θ_{τ q}(x') ∑ k, m q k Θ_{σ q k}(y')` at corresponding regular
elements. Its page has the exact statement.

## Why the implication holds

This is the global argument of Deligne–Kazhdan–Vignéras (*Représentations des algèbres centrales
simples p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984,
§B.1.a–e).

1. *Globalization.* Realize `F` and `D` as the completions at a finite place `v` of a number
   field `K` and of a central division algebra `A` over `K` which is a division algebra at `v`
   and at one further finite place `w` and split elsewhere
   (`TwoPlaceDivisionGlobalizationStatement`). After a twist, the central character of `B` may
   be assumed of finite order.
2. *An automorphic representation of `Aˣ`.* Choose an auxiliary finite place `u` and a
   supercuspidal representation of `GL_n(K_u)`. The globalization of local representations of
   division algebras gives an irreducible summand of `L²([Aˣ])` with components `B` at `v`, the
   trivial representation at `w` and the supercuspidal representation at `u`.
3. *Trace comparison.* Apply hypothesis 1 to tests that match at `v`, `w`, are fixed by the
   integral subgroups outside a finite set `T` of places, and are an auxiliary cuspidal test at
   `u` that isolates the supercuspidal representation. Expand both sides with hypothesis 2 and
   with the spectral decomposition of the compact quotient `[Aˣ]`, and factor each term with
   hypothesis 3. The exact constants of hypotheses 1 and 3 make the coefficients of the
   resulting identity natural multiplicities.
4. *Isolation* (DKV, §B.1.b). Fix the spherical Hecke characters of the summand of step 2 at
   the finite places outside `T` and its archimedean component. Linear independence of
   characters at the places of `T` other than `v`, `w`, `u`, and the separation of unitary
   characters at the infinite places, restrict both sides to the terms with these components.
   Hypothesis 4 makes the division side a finite sum, and the strong multiplicity one of
   hypothesis 2 leaves at most one term on the split side.
5. *Characters* (DKV, §B.1.c). The matching integral formula
   (`DivisionMatchingIntegralStatement`) and tests of small support turn the identity of traces
   at `v`, `w` into an identity of characters at corresponding regular elements. At tests on
   which the division characters equal the dimensions, the division side is positive, so the
   split side has exactly one term. Its local components at `v` and `w` are generic by
   hypothesis 5. Their characters do not vanish on the elliptic set, so they are
   square-integrable modulo the centre.

Steps 3 and 4 also use the trace class property of the integrated operators of irreducible
unitary representations of `GL_n(K ⊗ ℝ)` and the separation of their characters
(`ArchimedeanUnitaryTraceClassStatement`, `ArchimedeanUnitaryCharacterSeparationStatement`).
These are not hypotheses of the implication.

## Provenance

This is derived content, formulated for the Library: an implication between Library statements
that isolates the global theorems on which the argument of Deligne–Kazhdan–Vignéras, §B.1.a–e,
rests in the Library's formulation of the two-place character identity.
