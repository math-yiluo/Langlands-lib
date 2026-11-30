# Local genericity of the summands of the canonical cuspidal `L²([GL_n])`

Module `Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement`. It
defines the proposition `GeneralLinearCanonicalCuspidalLocalGenericityStatement` and contains no
proof.

## Statement

Let `E` be a number field, `r : ℕ` and `G = GL_{r+1}` over `E`, the group scheme
`GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)`. Let `R` be the right
regular representation of `G(𝔸_E)` on the canonical space `L²([G])`
(`RestrictionSplitCentre.canonicalL2RightAction`, with the central split torus character
`centralSplitTorusCharacter`). Let:

- `P` be a closed subspace of `L²([G])` that is irreducible and invariant under `R`
  (`Langlands.Analysis.IsIrreducibleSubrepresentation R P`) and contained in the cuspidal
  subspace `RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule … parabolicDynamic hG`;
- `p` a finite place of `E` and `ρ` a representation of `GL_{r+1}(E_p)`
  (`GeneralLinear (r + 1) (FiniteCompletion E p)`) on a complex vector space `V`, irreducible
  (`Representation.IsIrreducible`) and admissible (`IsAdmissible`, for the topology of `E_p`);
- `j : V → L²([G])` a nonzero linear map with range in `P` such that
  `j (ρ g x) = R (ι_p g) (j x)` for all `g ∈ GL_{r+1}(E_p)` and `x ∈ V`. Here `ι_p` is the
  inclusion of `GL_{r+1}(E_p)` into `G(𝔸_E)` at the place `p`: `ofPlace E G (.inr p)` after the
  inverse of `Langlands.TraceFormula.localGLEquiv E (r + 1) (.inr p)`.

Then for every unitary additive character `ψ` of `E_p` (`UnitaryAdditiveCharacter`, continuous
and nontrivial), `ρ` is `ψ`-generic: `Whittaker.IsGeneric ψ r ρ`. By its definition
(`Langlands/Representation/Whittaker/GeneralLinear.lean`) this means that `ρ` is irreducible
and admissible and has a nonzero linear functional `λ` with `λ (ρ u x) = θ_ψ(u) λ x` for all
upper unipotent `u`. Here `θ_ψ(u) = ψ(u₁₂ + u₂₃ + ⋯ + u_{r,r+1})` is the standard character
(`standardCharacter ψ r`).

In words: every irreducible admissible representation of a local group `GL_{r+1}(E_p)` that
occurs in an irreducible summand of the cuspidal spectrum of `GL_{r+1}` is generic.

## Derivation from the literature

Write `G_p = GL_{r+1}(E_p)` and `G^p = G(𝔸_E^p)` for the points away from `p` (including the
archimedean places), so that `G(𝔸_E) = G_p × G^p`.

1. *The automorphic representation.* The space `P` is an irreducible unitary representation
   of `G(𝔸_E)` occurring in the cuspidal spectrum. Its smooth vectors form a cuspidal
   automorphic representation `π` of `A_G \ G(𝔸_E)` (Getz–Hahn, Theorem 9.7.3; Theorem 6.6.3
   for the space of smooth vectors). It factors as `π ≅ ⊗'_v π_v` with irreducible admissible
   local components `π_v` (Getz–Hahn, Theorem 6.6.1 for the archimedean and finite parts,
   Theorems 5.7.1 and 5.7.2 of Flath for the finite part).
2. *Splitting off the place `p`.* The group `G_p` is of type I (Getz–Hahn, Theorem 3.10.2).
   Hence the irreducible unitary representation `P` of `G_p × G^p` is a Hilbert space tensor
   product `P ≅ H_p ⊗̂ H^p` of irreducible unitary representations `H_p` of `G_p` and `H^p` of
   `G^p`, by Folland's Theorem 7.25 as cited in the proof of Getz–Hahn, Theorem 6.6.1. The space
   `H_p^sm` of smooth vectors of `H_p` is irreducible (Getz–Hahn, Proposition 5.3.8) and
   admissible (Theorem 5.3.9). By the uniqueness of the factorization (Theorem 5.7.2 (ii) and
   Theorem 5.7.1), `H_p^sm` is isomorphic to the local component `π_p`.
3. *Identification of `ρ`.* Choose `x₀ ∈ V` with `j(x₀) ≠ 0`. Since `j(x₀) ≠ 0` in
   `H_p ⊗̂ H^p`, there is `η ∈ H^p` such that the partial inner product
   `T_η : H_p ⊗̂ H^p → H_p`, `a ⊗ b ↦ ⟨b, η⟩ a`, does not vanish at `j(x₀)`. The map `T_η` is
   continuous and `G_p`-equivariant, so `T_η ∘ j : V → H_p` is a nonzero `G_p`-equivariant
   linear map. Every `x ∈ V` is fixed by a compact open subgroup of `G_p` (`ρ` is smooth),
   hence so is `T_η (j x)`, and the image lies in `H_p^sm`. The kernel of `T_η ∘ j` is an
   invariant subspace different from `V`, hence zero because `ρ` is irreducible. The image is
   a nonzero invariant subspace of the irreducible `H_p^sm`, hence all of it. So
   `ρ ≅ H_p^sm ≅ π_p`. The statements `GroupSchemeL2RestrictedTraceFactorizationStatement` and
   `GroupSchemeL2ExactRestrictedTraceFactorizationStatement` of the Library contain this
   identification as their uniqueness clause, for representations of the local points
   `PlaceGroupPoints E G (.inr p)`: an irreducible smooth representation with a nonzero
   equivariant map into `P` is isomorphic to the local component.
4. *Genericity of `π_p`.* Let `ψ_𝔸 : E \ 𝔸_E → ℂ^×` be a nontrivial character and `θ` the
   standard character of the upper unipotent group `N(𝔸_E)` attached to it. Every smooth
   vector `φ` of `π` has the Whittaker expansion
   `φ(g) = ∑_{γ ∈ N_{n-1}(E) \ GL_{n-1}(E)} W_φ(diag(γ, 1) g)`, with
   `W_φ(g) = ∫_{[N]} φ(n g) θ(n)⁻¹ dn` (Getz–Hahn, Theorem 11.3.6; Shalika 1974, Theorem 5.9).
   So `W_φ ≠ 0` for every nonzero smooth vector `φ`, and `π` is globally `θ`-generic. The
   local components of a globally generic `π ≅ ⊗'_v π_v` are generic (Getz–Hahn, remark after
   (11.6), and Exercise 11.3; Shalika 1974, introduction): `π_p` has a nonzero
   `θ_p`-Whittaker functional, where `θ_p` is the standard character for the local
   component `ψ_p` of `ψ_𝔸`, which is nontrivial. Composing it with the isomorphism
   `ρ ≅ π_p` of step 3 gives a nonzero `θ_p`-Whittaker functional on `V`.
5. *Change of character.* Every nontrivial character of `E_p` is `ψ_p(a ·)` for some
   `a ∈ E_p^×` (Getz–Hahn, Lemma C.1.1). Conjugation by `diag(a^r, a^{r-1}, …, 1)` carries the
   standard character of `ψ_p` to that of `ψ_p(a ·)`. Hence `ψ_p`-genericity implies
   `ψ`-genericity for every nontrivial unitary `ψ` (Getz–Hahn, Exercise 11.1).

## Relation to results in the Library

- `Langlands/Automorphic/CuspidalUnitaryLocalGenericity.lean` proves
  `CuspidalUnitaryLocalGenericityStatement` (theorem `cuspidalUnitaryLocalGenericity`). It is the
  same assertion for the local components of a `CuspidalSpectralPresentation` of a cuspidal
  operator realization with unitary central character, on the canonical `p`-adic field model
  `CompletionPadic.padicField v`. `CuspidalSpectralPresentation.exists_generic_at_completion`
  in the same file gives genericity at the actual completion `FiniteCompletion F v` for some
  nontrivial unitary `ψ`. `CuspidalLocalGenericityStatement` states the version without the
  central character hypothesis.
- `GeneralLinearSummandLocalFactorStatement`
  (`Langlands/TraceFormula/GeneralLinearSummandLocalFactor.lean`) states, for irreducible
  summands of the cuspidal subspace in the model `fullAEL2CuspidalSubmodule` (the quotient by
  `G(F)` and the positive real points of a central split torus), a generic irreducible
  admissible local factor over a given `p`-adic field identified with the completion.
- `generalLinearCanonicalCuspidalSummandRealization`
  (`Langlands/Automorphic/GeneralLinearCanonicalCuspidalSummandRealizationProof.lean`) proves
  `GeneralLinearCanonicalCuspidalSummandRealizationStatement`. Every irreducible closed
  invariant subspace of the canonical cuspidal subspace of `L²([GL_{r+1}])` is the closure of
  the classes of the forms of a cuspidal operator realization, equivariantly for the local
  actions.

The present statement is formulated directly for the summands `P` of the canonical `L²([G])`
and arbitrary equivariant embeddings of local representations. This is the form in which local
components arise from the trace factorization statements and from
`GeneralLinearCuspidalTestSpectralExpansionStatement`
(`Langlands/TraceFormula/GeneralLinearCuspidalTestSpectralExpansionStatement.lean`), whose
summands lie in the same cuspidal subspace.

## Sources and provenance

- Getz–Hahn, *An introduction to automorphic representations, with a view toward trace
  formulae*, Graduate Texts in Mathematics 300 (2024), registered
  `getz-hahn-2024-automorphic-representations`. In chapter 11, printed page = PDF page − 11.
  - Definition 11.3.3, p. 295 (PDF p. 306): `ψ`-generic irreducible admissible
    representations;
  - global Whittaker functions (11.6), global genericity and the remark that the local
    components of a globally `ψ`-generic `π ≅ ⊗_v π_v` are `ψ_v`-generic (Exercise 11.3),
    p. 297 (PDF p. 308);
  - Theorem 11.3.6 (Whittaker expansion), p. 298 (PDF p. 309): every smooth vector of a
    cuspidal automorphic representation of `A_{GL_n} \ GL_n(𝔸_F)` is the sum of its Whittaker
    function over `N_{n-1}(F) \ GL_{n-1}(F)`, for any generic character; the text before it
    states that all cuspidal automorphic representations of `GL_n` are generic;
  - Exercises 11.1 and 11.3, p. 314 (PDF p. 325): independence of the generic character, and
    local genericity of the components of a globally generic cuspidal representation;
  - Theorem 3.10.2, p. 97 (PDF p. 113): `G(F)` is of type I for an affine algebraic group over
    a local field of characteristic zero;
  - Proposition 5.3.8 and Theorem 5.3.9, p. 141 (PDF p. 156): smooth vectors of an
    irreducible unitary representation of a `p`-adic reductive group form an irreducible
    representation, and irreducible unitary representations are admissible;
  - Theorems 5.7.1 (Flath) and 5.7.2, pp. 152–153 (PDF pp. 167–168): factorization of
    irreducible admissible representations of `G(𝔸^∞)` and of products of groups of td-type,
    with uniqueness of the factors;
  - Theorem 6.6.1, p. 170 (PDF p. 184): an irreducible unitary representation of `G(𝔸_F)`
    is the Hilbert tensor product of its archimedean and finite parts; the proof cites
    Folland's Theorem 7.25 (a product with a type I factor) and type I. Theorem 6.6.3, p. 171:
    the smooth vectors;
  - Theorem 9.7.3, pp. 265–266 (PDF pp. 277–278): cuspidal automorphic representations and
    the irreducible summands of `L²_cusp([G])`;
  - Lemma C.1.1, p. 552 (PDF p. 557): the nontrivial characters of a local field are the
    `x ↦ ψ(α x)`, `α ≠ 0`.
- Shalika, *The multiplicity one theorem for `GL_n`*, Ann. of Math. (2) 100 (1974), 171–193,
  registered `shalika-1974-multiplicity-one` (printed page = PDF page + 169):
  - Theorem 5.9, p. 188 (PDF p. 19): the Whittaker expansion
    `f(e) = ∑_{t ∈ U_{n-1}(k) \ GL_{n-1}(k)} W_f(d[t])` of a cusp form `f` on `GL_n`;
  - introduction, p. 173 (PDF p. 4): the multiplicity one theorem and the corollary that the
    local components of a cusp form on `GL_n` are nondegenerate (generic).

This is derived content: the proposition restates the cited results for the Library's
canonical `L²([G])`, for an arbitrary finite place and an arbitrary equivariant embedding of an
irreducible admissible local representation. It differs from the sources in the following
points.

- The sources state genericity for the abstract local components `π_v` of `π ≅ ⊗'_v π_v`.
  Here the local representation is any irreducible admissible `ρ` with a nonzero equivariant
  map into `P`. Steps 2 and 3 of the derivation identify `ρ` with `π_p`.
- The sources work with the right regular representation on `L²_cusp([G])` for
  `A_G \ G(𝔸_F)`. Here the cuspidal subspace is the Library's
  `canonicalFullAEL2CuspidalSubmodule` of the canonical `L²` space, defined with the central
  split torus character and the parabolic subgroups `parabolicDynamic`.
- The conclusion holds for every nontrivial continuous unitary additive character of `E_p`,
  through the change of character in step 5.
