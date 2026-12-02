# Geometric connectedness of the support of an effective ample divisor

The module `Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedProof` proves
the proposition `Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedStatement`
(module `AmpleDivisorGeometricallyConnectedStatement`):

- `Langlands.AlgebraicGeometry.Picard.ampleDivisorGeometricallyConnected :
  AmpleDivisorGeometricallyConnectedStatement.{u}`.

In words: let `k` be a field, `q : W ⟶ Spec k` smooth of relative dimension `d + 2`, proper and
geometrically connected, `M` an ample line bundle on `W`, `t` a global section of `M ^ n` with
`n ≥ 1`, and `j : Y ⟶ W` a closed immersion whose image is the vanishing locus of `t` (the
complement of the generation locus `M.sectionOpen t`). Then `j ≫ q : Y ⟶ Spec k` is
geometrically connected.

## Proof

The theorem is a single term combining two results of the Library.

1. `Langlands.AlgebraicGeometry.Picard.AmpleDivisorZeroLocus.ampleDivisorGeometricallyConnected_of_vanishing`
   (module `AmpleDivisorZeroLocusConnected`) derives `AmpleDivisorGeometricallyConnectedStatement.{u}`
   from `AmpleInverseFirstCohomologyVanishingStatement.{u}`. For `X` smooth of relative
   dimension `d + 2`, proper and connected over an algebraically closed field `Ω`, `M` ample
   and `t` a section of `M ^ n` with `n ≥ 1`, it proves that the vanishing locus of `t` is
   connected (nonempty and preconnected). It takes a section `σ` of `M ^ m`, a power of `t`, with the
   same vanishing locus as `t` and with `m` large enough that `H¹(X, M⁻ᵐ) = 0`.
   - Nonempty: if `σ` generated `M ^ m` everywhere, then `M ^ m` would be trivial; as it is
     ample (`m ≥ 1`), the proper structure map `X ⟶ Spec Ω` would be finite, which is
     impossible since `X` has dimension `d + 2 ≥ 2`.
   - Preconnected: if the generation locus of `σ` is empty, the vanishing locus is all of
     the connected scheme `X`. Otherwise `σ` is a regular section, because `X` is integral,
     and the ideal sheaf of the zero scheme `Z` of `σ` is isomorphic to `M⁻ᵐ`. Its `H¹`
     vanishes, so `Γ(X, 𝒪_X) ⟶ Γ(Z, 𝒪_Z)` is surjective; as `Γ(X, 𝒪_X)` is a field,
     `Γ(Z, 𝒪_Z)` has no nontrivial idempotents and `Z`, whose image is the vanishing locus,
     is preconnected.

   The general case is reduced to this one by base change to an algebraic closure of an
   arbitrary field extension of `k`. The module's Markdown page gives the details.
2. `Langlands.AlgebraicGeometry.Picard.ampleInverseFirstCohomologyVanishing`
   (module `AmpleInverseFirstCohomologyVanishingProof`) proves
   `AmpleInverseFirstCohomologyVanishingStatement.{u}`: for `X` smooth of relative dimension
   `d + 2` and proper over an algebraically closed field, connected, and `L` ample,
   `H¹(X, L⁻ᵐ) = 0` for all `m ≫ 0`.

The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Sources

Stacks Project, Section 33.48 "Enriques-Severi-Zariski" (tag 0FVD), Lemma 33.48.3 (tag 0FD9),
whose proof uses Lemma 33.48.2 (tag 0FD8: the vanishing of `H¹(X, 𝓛^{⊗-n})` for `n ≫ 0`).
Lemma 33.48.3 assumes the section regular. The statement proved here allows any section: on
the integral scheme `X` a section is regular unless it generates nowhere (for instance the zero
section), and then its vanishing locus is all of `X`. The statement is the connectedness step
in the proof of Lemma 10.3 of J. S. Milne, *Jacobian varieties*, which also reduces to an
algebraically closed base field.
