# Twisted characters from characters of an open subgroup

The module `Langlands.BaseChange.OpenSubgroupCliffordCharacter` proves a Clifford-theory
statement for twisted characters on a locally profinite group `G` (Hausdorff, locally compact,
totally disconnected). Let `H` be an open subgroup and `ρ` an irreducible admissible
representation of `G` on a complex vector space `V`. Let `A` be an endomorphism of `V` with
`ρ(g) ∘ A = c(g) · (A ∘ ρ(g))` for a function `c : G → ℂ`, where `c(g)^e = 1`, `c(g) = 1` exactly
for `g ∈ H`, `A^e = 1`, and `e > 0`. Suppose the character of every irreducible admissible
representation of `H` is given by a function that is locally constant near the points of `H`
satisfying a predicate `R`. Then the twisted character `φ ↦ tr(ρ(φ) ∘ A)` is given by a function
on `G` that is locally constant near every point of `G` satisfying `R`
(`exists_isTwistedCharacterFunction_of_openSubgroup`). All results are proved.

## Notation (Library)

- `twistedDistribution μ ρ hρ A` (module `Langlands.BaseChange.TwistedCharacter.Basic`): the
  distribution `φ ↦ tr(ρ(φ) ∘ A)`, the finite-rank trace of the integrated action composed with
  `A`. `Character.distribution μ ρ hρ` is the ordinary character, `φ ↦ tr ρ(φ)`.
- `IsTwistedCharacterFunction ρ hρ A Θ` and `IsCharacterFunction ρ hρ Θ` (module
  `Langlands.BaseChange.CharacterFunction`): for every Haar measure `μ` (Borel σ-algebra), `Θ` is
  locally integrable and represents the twisted, respectively ordinary, character.
- `Subrepresentation`, `Subrepresentation.toRepresentation` and `Representation.IsIrreducible`
  are Mathlib's. `IsAdmissible` is the Library's (smooth, with finite-dimensional fixed vectors
  for every open subgroup).

## Declarations

### Open subgroups

- `extendByZero H Θ : G → ℂ` extends `Θ : H → ℂ` by zero. `extendByZero_coe` and
  `extendByZero_of_not_mem` give its values.
- `restrictTestFunction H hH : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H` restricts test
  functions to the open subgroup `H`. The restriction is compactly supported because `H` is
  closed (`Subgroup.isClosed_of_isOpen`).
- `extendByZero_eventually_eq`: if `Θ` is locally constant near `g ∈ H`, its extension is locally
  constant near `g` in `G`, because `H` is open. Near `g ∉ H` the extension vanishes on the open
  set `G ∖ H`.
- `measurableEmbedding_subtypeVal`, `isHaarMeasure_comap_subtypeVal`: the inclusion of `H` is a
  measurable embedding, and the restriction `μ.comap (↑)` of a Haar measure `μ` of `G` is a Haar
  measure of `H` (Mathlib's `IsHaarMeasure.comap` for open embeddings).
- `integral_comap_subtypeVal`: `∫_H F(h) d(μ|_H) = ∫_G 1_H F dμ`.
- `locallyIntegrable_extendByZero`: if `Θ` is locally integrable on `H` for `μ|_H`, its
  extension by zero is locally integrable on `G` for `μ`. A compact `k ⊆ G` meets `H` in the
  compact set `k ∩ H`, and the integral over `k` of the extension is the integral of `Θ` over
  the preimage of `k` in `H`.

### Twisted distributions

- `twistedDistribution_add`, `twistedDistribution_zero`, `twistedDistribution_sum`: the twisted
  distribution is additive in the endomorphism.
- `twistedDistribution_eq_distribution_of_cut`: let `W` be an `H`-stable subspace (a
  subrepresentation of the restriction `ρ ∘ H.subtype`) and `P` an endomorphism with image in
  `W` such that, for `w ∈ W`, `P(ρ(g) w) = ρ(g) w` if `g ∈ H` and `P(ρ(g) w) = 0` if `g ∉ H`.
  Then `tr(ρ(φ) ∘ P) = tr ρ_W(φ|_H)` for the measure `ν = μ|_H` on `H`. Proof: for `w ∈ W`, every
  linear functional `L` on `W` gives
  `L(ρ_W(φ|_H) w) = ∫_H φ(h) L(ρ(h) w) dν = ∫_G φ(g) L(P ρ(g) w) dμ = L(P ρ(φ) w)`
  (Library's `Hecke.integratedAction_dual` and `integral_comap_subtypeVal`), so
  `ρ_W(φ|_H) = P ∘ ρ(φ)` on `W`. With `S` the finite-dimensional image of `ρ(φ)`, both traces
  are the trace on `S` of `s ↦ ρ(φ)(P s)` (`FiniteRankEnd.trace_eq_of_factorization`, applied to
  the factorizations `ρ(φ) ∘ P = ι_S ∘ (ρ(φ) ∘ P)` and `ρ_W(φ|_H) = (P ∘ ι_S) ∘ (ρ(φ) ∘ ι_W)`).

### Eigenprojectors

For `A` with `A^e = 1` and `z` with `z^e = 1`, `eigenProjector A e z = e⁻¹ Σ_{j<e} z⁻ʲ Aʲ`.

- `mul_eigenProjector`: `A ∘ P_z = z P_z`. The sum is invariant under the shift `j ↦ j + 1`
  because `z⁻ᵉ Aᵉ = 1`.
- `pow_apply_of_eigen`: on an eigenvector with eigenvalue `ν`, `Aʲ` acts by `νʲ`.
- `eigenProjector_apply_of_eigen_eq`, `eigenProjector_apply_of_eigen_ne`: `P_z` fixes the
  `z`-eigenvectors and kills the `ν`-eigenvectors for `e`-th roots of unity `ν ≠ z` (geometric
  sum of `(z⁻¹ν)ʲ`).
- `sum_eigenProjector`: for a primitive `e`-th root of unity `ζ`, `Σ_{k<e} P_{ζ^k} = 1`, since
  `Σ_{k<e} (ζ^{-j})^k` is `e` for `j = 0` and `0` for `0 < j < e`. Hence
  `A = Σ_{k<e} ζ^k P_{ζ^k}`.

### Irreducibility and admissibility

- `isIrreducible_of_cut`: in the setting of the cut lemma, if moreover `P` fixes `W` pointwise,
  `ρ` is irreducible and `W ≠ 0`, then `W` is an irreducible representation of `H`. For a nonzero
  `H`-stable `U ⊆ W`, the span of the translates `ρ(g) U` is a nonzero `G`-stable subspace, hence
  `V`. `P` maps it into `U`, and `P w = w` for `w ∈ W`, so `U = W`.
- `isAdmissible_subrepresentation_restrict`: a subrepresentation of the restriction of an
  admissible representation to an open subgroup is admissible. An open subgroup of `H` is open in
  `G`, and its fixed vectors in `W` lie in the finite-dimensional fixed vectors in `V`.

### Clifford theory

- `apply_eigen_of_twist`: `ρ(g)` maps the `z`-eigenspace of `A` into the `c(g)⁻¹ z`-eigenspace.
- `eigenSubrepresentation`: when `c = 1` on `H`, the eigenspace `Module.End.eigenspace A z` is a
  subrepresentation of the restriction of `ρ` to `H`.
- `exists_isTwistedCharacterFunction_of_openSubgroup` (main result). Let `ζ = exp(2πi/e)`. For
  `k < e` let `V_k` be the `ζ^k`-eigenspace and `P_k = P_{ζ^k}`. By `apply_eigen_of_twist` and
  the eigenprojector lemmas, `P_k` cuts out `V_k` in the sense of the cut lemma: `ρ(g)` maps `V_k` into
  the `c(g)⁻¹ ζ^k`-eigenspace, which is `V_k` for `g ∈ H` and a different eigenspace for `g ∉ H`. Each
  `V_k` is admissible, and irreducible when nonzero. Let `Θ_k` be the given character function of
  `V_k`, or `0` if `V_k = 0`; in that case the character vanishes because the space is zero. The
  function is `Θ = extendByZero H (Σ_k ζ^k Θ_k)`. For a Haar measure `μ` on `G` and `ν = μ|_H`:
  `tr(ρ(φ) ∘ A) = Σ_k ζ^k tr(ρ(φ) ∘ P_k) = Σ_k ζ^k tr ρ_{V_k}(φ|_H) = Σ_k ζ^k ∫_H φ Θ_k dν
  = ∫_G φ Θ dμ`. The products `φ|_H Θ_k` are integrable because `φ|_H` is continuous with
  compact support and `Θ_k` is locally integrable. Local integrability and local constancy of `Θ`
  come from the lemmas on `extendByZero`.

## Sources

- Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
  645 (2010), source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe` (PDF
  page = printed page − 40), 2.7, printed pp. 50–51. For `π ≅ κπ` irreducible and
  `G⁰ = ker(κ ∘ det)`, they decompose `π` restricted to `G⁰` by Clifford theory, define the
  operator `B` acting on the summands by roots of unity, and write
  `tr(π(φ) ∘ B) = Σ_x κ(x) tr ρ^x(φ|_{G⁰})`, from which the twisted character function is the
  corresponding combination of characters of `G⁰`, extended by zero. The module proves this for a
  general open subgroup `H` cut out by a root-of-unity valued `c`, with the eigenspaces of `A` in
  place of the conjugates `ρ^x`. The eigenprojector, cut and irreducibility arguments are the
  module's own implementation.
