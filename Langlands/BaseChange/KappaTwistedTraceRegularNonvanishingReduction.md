# Regular nonvanishing of `κ`-twisted traces from local integrability

The module `Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingReduction` states and
proves that the local integrability of `κ`-twisted characters of `GL_n(F)` implies that
`κ`-twisted traces are detected by test functions supported in the regular semisimple set. It
also proves a generic nonvanishing lemma for twisted traces on locally profinite groups.

## Statement

`KappaTwistedTraceRegularNonvanishingFromLocalIntegrabilityStatement.{u, uV}` is the implication

`KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV} → KappaTwistedTraceRegularNonvanishingStatement.{u, uV}`

with the same two universe parameters in the premise and in the conclusion (the field `F` and
the representation space `V`). Both propositions are in the Library:

- `KappaTwistedCharacterLocalIntegrabilityStatement` (module
  `Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityStatement`): for a nonarchimedean
  local field `F` of characteristic zero, `n : ℕ`, a character `κ : Fˣ →* Circle`, an
  irreducible admissible representation `π` of `GL_n(F)` and `A` with `IsKappaIntertwiner κ π A`,
  the twisted character `φ ↦ tr(π(φ) ∘ A)` is represented by a function `Θ`, locally integrable
  for every Haar measure (`IsTwistedCharacterFunction π hπ A Θ`), that is locally constant near
  every regular semisimple element (Henniart–Lemaire 2010, 2.7).
- `KappaTwistedTraceRegularNonvanishingStatement` (module
  `Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingStatement`): in the same situation,
  for every Haar measure `μ` on `GL_n(F)` some Schwartz–Bruhat function `φ` with
  `IsRegularSupported φ` has `twistedDistribution μ π hπ A φ ≠ 0`.

The theorem `kappaTwistedTraceRegularNonvanishingFromLocalIntegrability` proves the implication.

## Generic lemma

`exists_twistedDistribution_eq_one_of_scalar_twist`: let `G` be a Hausdorff, locally compact,
totally disconnected topological group with its Borel σ-algebra and a Haar measure `μ`, `ρ` an
irreducible admissible representation of `G` on a complex vector space `V`, `A ≠ 0` an
endomorphism of `V` and `c : G → ℂ` a function with `ρ(g) ∘ A = c(g) · (A ∘ ρ(g))` for every `g`.
Then `twistedDistribution μ ρ hρ A φ = 1` for some Schwartz–Bruhat function `φ`. No property of
`c` is assumed. For `GL_n(F)` and `c(g) = κ(det g)` the hypothesis is `IsKappaIntertwiner κ π A`.

Proof:

1. Choose `v` with `A v ≠ 0`. By smoothness, open subgroups `U₁` and `U₂` fix `v` and `A v`. The
   Library's `Hecke.TestFunction.commonCompactOpenBiInvariance` gives a compact open subgroup
   `K ≤ U₁ ⊓ U₂`.
2. For `k ∈ K`, applying the hypothesis to `v` gives `A v = c(k) · A v`, so `c(k) = 1`. Hence `A`
   commutes with `ρ(k)` for `k ∈ K` and maps the `K`-fixed space `V^K` into itself; its
   restriction `A'` to `V^K` satisfies `A' v ≠ 0`.
3. `V^K` is finite dimensional (admissibility) and, being nonzero, is a simple module over the
   Hecke corner `H_K` (`CompactCoefficientClass.isSimpleModule_fixedVectors`, Bernstein–Zelevinsky
   1976, 2.10). Choose a linear form `ℓ` on `V^K` with `ℓ(A' v) = 1`
   (`Module.Projective.exists_dual_eq_one`). By Burnside's theorem
   (`RankOneGraded.exists_forall_eq_smul_of_isSimpleModule`) some `e ∈ H_K` acts on `V^K` as the
   rank-one operator `x ↦ ℓ(x) v`.
4. By `twistedDistribution_corner_of_preserves_fixedVectors` (module
   `Langlands.BaseChange.TwistedCharacter.LinearIndependence`), the twisted trace of the test
   function of `e` is the trace on `V^K` of `x ↦ ℓ(A' x) v`, which is `ℓ(A' v) = 1`
   (`LinearMap.trace_smulRight`).

This is the argument of step 2 of the sketch on the page of
`KappaTwistedTraceRegularNonvanishingStatement`, with a rank-one operator in place of a general
element of `End(V^K)`.

## Proof of the implication

Fix `F`, `n`, `κ`, `π`, `A` and a Haar measure `μ`, and let `Θ` be the function supplied by
`KappaTwistedCharacterLocalIntegrabilityStatement`.

1. `Θ` is nonzero at some regular semisimple `g`. Otherwise `Θ` vanishes on the regular
   semisimple set, whose complement is `μ`-null by the Library theorem
   `regularSemisimpleOpenConull` (`RegularSemisimpleOpenConullStatement`, module
   `Langlands.BaseChange.RegularSetOpenConull`). Then `Θ = 0` almost everywhere, so
   `tr(π(f₀) ∘ A) = ∫ f₀ Θ dμ = 0` for the test function `f₀` of
   `exists_twistedDistribution_eq_one_of_scalar_twist` (with `c(g) = κ(det g)`), contradicting
   `tr(π(f₀) ∘ A) = 1`.
2. `Θ` is locally constant near `g`, so by `IsTwistedCharacterFunction.hasTwistedCharacterValue`
   (module `Langlands.BaseChange.CharacterFunction`) the twisted distribution has the local value
   `Θ(g) ≠ 0` at `g` for `μ`.
3. The regular semisimple set is open (`regularSemisimpleOpenConull`) and contains `g`; a Haar
   measure is finite on compact sets and positive on nonempty open sets. So
   `exists_support_subset_ne_zero_of_hasLocalValue` (module
   `Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`) gives a test function
   supported in the regular semisimple set with nonzero twisted trace.

The proof is that of `twistedTraceRegularNonvanishingFromLocalIntegrability` (module
`Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`) for the Galois twist on
`GL_n(E)`, with the generic lemma above in place of `exists_twistedDistribution_eq_one`.

## Sources

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math. 645
(2010), source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe` (PDF page =
printed page − 40): 2.7, printed pp. 50–51, gives the twisted character function `Θ^A_π`,
locally constant on `G_reg` and locally `L¹` with `tr(π(φ) ∘ A) = ∫_{G_reg} Θ^A_π φ`; 4.10,
printed p. 77, uses `κ`-lifts whose twisted character does not vanish identically on `G_reg`.
The Lean proof derives this nonvanishing from the nonvanishing of the twisted distribution and
the nullity of the non-regular set.
