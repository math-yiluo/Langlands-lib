# Irreducible summands of canonical `L²([GL_{r+1}])` are realized by automorphic forms

The module `Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationProof` proves the
proposition `Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearCanonicalSummandRealizationStatement`
of the module `Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationStatement`, unchanged,
as the theorem

- `Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearCanonicalSummandRealization`.

For a number field `F` with compact additive adele quotient and an irreducible closed invariant
subspace `P` of canonical `L²([GL_{r+1}])`, it produces an irreducible automorphic operator
subquotient `Q` with zero denominator and an injective linear map `j` that sends each form to its
`L²` class, has range dense in `P` and intertwines the finite local actions
(`IsCanonicalL2SummandRealization P Q j`). No cuspidality is assumed.

## Two results on the positive-central quotient

The module proves two results in the namespace `Langlands.Automorphic.GroupSchemeFunctions`. They
are stated in the setting of the module `Langlands.Automorphic.GeneralLinearClosedSubspaceForms`:
a split torus `T` with central `i : T → GL_{r+1}` (injective character restriction with image of
finite index), the `L²` space `E` of the positive-central rational quotient with its bounded right
action `ρ` of the adelic group, and a closed `ρ`-invariant submodule `A` of `E`. "Minimal" means
that every closed `ρ`-invariant submodule of `A` is `0` or `A`. `closedSubspaceRealization` is the
operator realization of all stable automorphic functions of `GL_{r+1}` whose classes lie in `A`,
and `closedSubspaceClassMap` is the linear map sending such a form to its class.

- `closedSubspaceClassMap_closure`: if `A` is nonzero and minimal, the closure of the range of
  `closedSubspaceClassMap` is `A`. The closure `H` of the range is contained in `A` because each
  class lies in `A` (`closedSubspaceClassMap_mem`) and `A` is closed. It is `ρ`-invariant by
  `generalLinearQuotientFormClassClosure`, which holds for any operator realization with a class
  map. It is nonzero: `closedSubspaceRealization_ne_bot` gives a nonzero form, and its class is
  nonzero by `closedSubspaceClassMap_injective`. Minimality gives `H = A`.
- `closedSubspaceRealization_isIrreducible`: if `A` is nonzero and minimal, the realization is
  irreducible under the whole automorphic operator algebra. By
  `operatorRealization_isIrreducible_of` it suffices to show that a nonzero subrealization `W` has
  the whole carrier. The argument is that of `generalLinearSummandFormsIrreducible` (module
  `Langlands.Automorphic.GeneralLinearSummandFormsIrreducibleProof`) without the cuspidal
  subspace.
  1. Choose a nonzero form `f` of `W` and let `R₀ = generatedFormOperatorRealization` of `f`. It
     lies in `W` (`generatedFormOperatorRealization_le_iff`) and is jointly admissible by
     `generatedFormAdmissibility_of_harishChandraFiniteness` applied to `harishChandraFiniteness`.
  2. Restricting the class map to `R₀` gives `j₀`. As in the density result, the closure of the
     range of `j₀` lies in `A`, is `ρ`-invariant and contains the nonzero class of `f`, so it is
     `A`.
  3. Hence the range of the whole class map lies in the closure of the range of `j₀`, and
     `generalLinearQuotientJointRecovery` puts it in the range of `j₀`. For a form `h` of the
     realization choose `x ∈ R₀` with the same class. Injectivity of the class map gives `x = h`,
     so `h ∈ R₀ ≤ W`.

## Proof of the statement

The private theorem `canonicalSummandRealization` in `Langlands.Automorphic.DiscreteHeckeIsolation`
carries out the following steps for the canonical split component and its positive quotient.

1. **Transport.** As in `exists_canonicalSummandFormRealization` (module
   `Langlands.Automorphic.GeneralLinearCanonicalSummandForms`), `canonicalL2Equiv` is an isometric
   equivalence `L` from `E` to canonical `L²`, and it intertwines `ρ` with
   `canonicalL2RightAction` (`canonicalL2Equiv_rightAction`). The preimage `A` of `P` is closed,
   `ρ`-invariant and nonzero, and its image is `P`. A closed invariant submodule of `A` has closed
   invariant image in `P` (an isometry is a closed embedding), so irreducibility of `P` makes `A`
   minimal.
2. **Forms.** Let `R = closedSubspaceRealization … A` with class map `Φ`. By the two results above,
   `R` is irreducible and the classes `Φ f` are dense in `A`.
3. **Zero denominator.** `Q` is the zero-denominator subquotient `R.toSubquotient`, irreducible by
   `toSubquotient_isIrreducible_iff`. Its denominator is `⊥` by definition.
4. **The map `j`.** The map `f ↦ L (Φ f)` on the numerator kills the zero denominator and descends
   to `j` on `Q.Space` by `Submodule.liftQ`, with `j (projection f) = L (Φ f)`.
   - `j` is injective because the projection is surjective and `L` and `Φ` are injective.
   - `IsCanonicalGeneralLinearFormClass` unfolds to `IsGeneralLinearFormClass` for
     `L⁻¹ (L (Φ f)) = Φ f`, which is `closedSubspaceClassMap_isClass`.
   - The range of `j` is the image under `L` of the range of `Φ`. A closed embedding commutes with
     closure, so the closure of the range of `j` is the image of `A`, which is `P`.
   - For the local equation, the action of `GL_{r+1}(F_p)` on `Q` descends from the action on `R`
     through the finite adelic inclusion. On `R`, `generalLinear_formClass_finiteRepresentation`
     turns finite translation of a form into `ρ` on its class,
     `canonicalL2LocalAction_apply_localInclusion` writes the local action on canonical `L²` as
     `canonicalL2RightAction` at the same adelic element, and `canonicalL2Equiv_rightAction`
     compares the two.

The main theorem `generalLinearCanonicalSummandRealization` applies `canonicalSummandRealization`
to the data of the statement. Its declaration needs `maxHeartbeats 6400000`. The theorem uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Comparison with the source

Getz–Hahn, Theorem 6.6.4, states that the `K`-finite vectors of a discrete automorphic
representation `V ⊂ L²([G])` form an automorphic representation. The book's proof takes
irreducibility and admissibility of `V_fin` from Theorem 6.6.2 and shows that each `K`-finite
vector is an automorphic form, with smoothness from Proposition 4.4.7, `Z(𝔤)`-finiteness from the
infinitesimal character (Corollary 4.6.3) and moderate growth from Lemma 4.4.13.

The proof here goes the other way: it starts from all automorphic forms in the convention of
Borel–Jacquet, §§4.1–4.2 (`Langlands.Automorphic.AutomorphicForms`), whose classes lie in the
summand. Their nonvanishing is `closedSubspaceRealization_ne_bot`, whose construction by
convolution and archimedean smoothing with the unitary Schur argument for the centre is described
in the Markdown of `Langlands.Automorphic.GeneralLinearClosedSubspaceForms`. Density and algebraic
irreducibility follow from minimality of the summand, invariance of class closures, Harish-Chandra
finiteness of a cyclic realization and recovery of classes. Neither the infinitesimal character
nor Lemma 4.4.13 is used. The proof does not identify the range of `j` with the space of `K`-finite
vectors of `P`; the statement asks only that this range be dense in `P`.

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 6.6.2,
  pp. 170–171 (PDF pp. 184–185); Theorem 6.6.4 with its proof, p. 172 (PDF p. 186).
- A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, in *Automorphic
  Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, part 1, 1979,
  pp. 189–202. `borel-jacquet-1979-automorphic`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, §§4.1–4.2, pp. 194–195
  (PDF pp. 189–190).
