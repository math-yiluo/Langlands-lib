# Nonzero ordinary traces on regularly supported norm tests from local integrability

The module `Langlands.BaseChange.RegularNormTraceNonvanishingReduction` states and proves that
Harish-Chandra's local integrability theorem for the characters of `GL_n(F)` implies that every
irreducible admissible character is detected by a Schwartz–Bruhat function supported in the
regular semisimple norms. This module does not prove `CharacterLocalIntegrabilityStatement`.

## Statement

`RegularNormTraceNonvanishingFromLocalIntegrabilityStatement.{u, v, uV}` is the implication

`CharacterLocalIntegrabilityStatement.{u, uV} → RegularNormTraceNonvanishingStatement.{u, v, uV}`

with the same field universe `u` and the same universe `uV` of representation spaces in the
premise and in the conclusion; `v`, the universe of the cyclic algebra, occurs only in the
conclusion. Both propositions are in the Library:

- `CharacterLocalIntegrabilityStatement` (module
  `Langlands.BaseChange.CharacterLocalIntegrabilityStatement`): for a nonarchimedean local field
  `F` of characteristic zero and every `n`, the character of every irreducible admissible
  representation `ρ` of `GL_n(F)` is represented by a function `Θ` (`IsCharacterFunction`, module
  `Langlands.BaseChange.CharacterFunction`: `Θ` is locally integrable for every Haar measure `μ`
  and `tr ρ(f) = ∫ f Θ dμ` for every Schwartz–Bruhat `f`) that is locally constant near every
  regular semisimple element (Harish-Chandra 1999, Theorem 16.3).
- `RegularNormTraceNonvanishingStatement` (module
  `Langlands.BaseChange.RegularNormTraceNonvanishingStatement`): for such `F`, a cyclic
  `F`-algebra `E` with group `⟨σ⟩` of order `l` and its module topology, `0 < n`, every
  irreducible admissible `π` of `GL_n(F)` and every Haar measure `μ` on `GL_n(F)`, some
  Schwartz–Bruhat `f` satisfies `IsRegularSupported f`, `VanishesOffNorms σ l μ f`, has
  `det g` in the image of the norm `Eˣ → Fˣ` whenever `f g ≠ 0`, and has
  `Character.distribution μ π hπ f ≠ 0`.

The theorem `regularNormTraceNonvanishingFromLocalIntegrability` proves the implication. The
hypothesis `0 < n` of the conclusion is not used by the proof. The Library's
`characterLocalIntegrability_of_twisted` (module
`Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction`) derives the premise from
`TwistedCharacterLocalIntegrabilityStatement.{u, u, uV}`, so a proof of either local
integrability statement gives `RegularNormTraceNonvanishingStatement` through this module.

## Proof

Fix `F`, `E`, `σ`, `l`, `n`, the representation `π` on `V` and the Haar measure `μ`, and give
`GL_n(F)` the topology of `Langlands.Group.GL.LocalFieldTopology` and its Borel σ-algebra.

1. **A small compact open subgroup of norms.** Part (a) of the Library's `normNeighbourhood`
   (a proof of `NormNeighbourhoodStatement`) gives a neighbourhood `U` of `1` all of whose
   elements satisfy `IsNorm σ l`. Since `π` is irreducible, `V` is nontrivial
   (`CharacterSeparation.nontrivial_of_isIrreducible`); choose `z ≠ 0`. Smoothness of `π` gives
   an open subgroup `H` fixing `z`, and `compactOpenSubgroupBasis` gives a compact open subgroup
   `J ⊆ U ∩ H`. Then `z` is a nonzero `J`-fixed vector.
2. **Nonzero trace on `J`.** Let `e` be the test function of the unit of the Hecke corner of `J`
   (the normalized indicator of `J`). By `CharacterSeparation.distribution_corner`,
   `tr π(e)` is the trace of the corner action of the unit on the `J`-fixed vectors, which is
   the identity map; its trace is the dimension of the `J`-fixed vectors, finite by admissibility
   and positive because it contains `z`. So `tr π(e) ≠ 0`.
3. **A regular point of `J` with nonzero character.** Take `Θ` from the premise. The regular
   semisimple set is open and its complement is `μ`-null (`regularSemisimpleOpenConull`). If `Θ`
   vanished at every regular semisimple point of `J`, then `e · Θ` would vanish almost
   everywhere (`e` vanishes off `J`), so `tr π(e) = ∫ e Θ dμ = 0`, contradicting step 2. Hence
   some regular semisimple `x ∈ J` has `Θ x ≠ 0`.
4. **The test function.** Near `x` the function `Θ` is constant, so the character distribution
   has the local value `Θ x` at `x` (`IsCharacterFunction.hasCharacterValue`). The Library's
   `exists_support_subset_ne_zero_of_hasLocalValue` (module
   `Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`), applied to the open set
   `J ∩ {regular semisimple}`, gives the characteristic function `f` of a compact open
   neighbourhood of `x` inside that set with `tr π(f) ≠ 0`.
5. **The three support conditions.**
   - `f` is supported in the regular semisimple set by construction.
   - Every point of the support of `f` lies in `J ⊆ U` and is therefore a norm. If `γ` is
     regular semisimple and not a norm, no conjugate `y⁻¹ γ y` is a norm (`isNorm_conj_iff`,
     module `Langlands.BaseChange.ConcordanceConjugation`, using `σ ^ l = 1`), so `f` vanishes on
     the conjugacy class of `γ`, and every orbital integral of `f` at `γ` is zero
     (`twistedOrbitalIntegral_eq_zero_of_forall`, module
     `Langlands.BaseChange.NearIdentityConcordance`, for the identity twist). This is
     `VanishesOffNorms σ l μ f`.
   - If `f g ≠ 0`, then `g` is associated with some `δ ∈ GL_n(E)`, and
     `IsNormAssociated.norm_determinant_units_eq` (module
     `Langlands.BaseChange.CyclicAlgebraDeterminant`) shows that `det g` is the norm of the unit
     `det δ` of `E`.

## Sources

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, notes by
DeBacker and Sally, University Lecture Series 16, AMS, 1999 (Library source
`harish-chandra-1999-admissible-invariant-distributions`): Theorem 16.3, printed p. 75, the
local integrability theorem that is the premise. Henniart–Lemaire, *Changement de base et
induction automorphe pour GL_n en caractéristique non nulle*, Mémoires de la SMF 124, 2011:
II.6.7, printed p. 123, the neighbourhood of `1` consisting of norms used in step 1, and
II.6.13, printed pp. 129–130, where a concordant pair with regular support and nonzero trace is
used in the same way. The argument of steps 2–4 is the one of the paired Markdown of
`Langlands.BaseChange.RegularNormTraceNonvanishingStatement`, with the dominated-convergence
approximation there replaced by the choice of a regular point with nonzero character value.
