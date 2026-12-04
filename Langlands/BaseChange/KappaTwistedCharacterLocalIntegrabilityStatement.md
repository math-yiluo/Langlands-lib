# Local integrability of `κ`-twisted characters of `GL_n(F)`

The module `Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityStatement` states, as
the proposition `KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV}`, that the twisted
character `φ ↦ tr(π(φ) ∘ A)` of an irreducible admissible representation `π` of `GL_n(F)`,
twisted by a nonzero intertwiner `A` from `(κ ∘ det) ⊗ π` to `π`, is a locally integrable
function that is locally constant near every regular semisimple element. Here `F` is a
nonarchimedean local field of characteristic zero and `κ` a character of `F^×`. The module
states this and does not prove it.

## Notation (Library and Mathlib)

- `IsKappaIntertwiner κ π A` (module `Langlands.BaseChange.KappaLift`): `A ≠ 0` and
  `π(g) ∘ A = κ(det g) · (A ∘ π(g))` for every `g ∈ GL_n(F)`. That is, `A` is a nonzero
  intertwiner from `(κ ∘ det) ⊗ π` to `π`, the convention of Henniart–Lemaire 2010, 2.6 and 2.7,
  where `A` is an isomorphism from `κπ` onto `π`.
- `IsTwistedCharacterFunction π hπ A Θ` (module `Langlands.BaseChange.CharacterFunction`): for
  every Haar measure `μ` on `GL_n(F)` (Borel σ-algebra), `Θ` is locally integrable for `μ` and
  `tr(π(φ) ∘ A) = ∫ φ Θ dμ` for every Schwartz–Bruhat function `φ`. The trace is the Library's
  `twistedDistribution μ π hπ A` (module `Langlands.BaseChange.TwistedCharacter.Basic`).
- `IsRegularSemisimple g` (module `Langlands.JacquetLanglands.RegularElliptic`): the
  characteristic polynomial of `g` is separable. In characteristic zero this is the regular set
  `G_reg` of Henniart–Lemaire and Harish-Chandra's `G'`.
- `IsAdmissible π`: `π` is smooth and has finite-dimensional fixed-vector spaces for open
  subgroups. `Representation.IsIrreducible` is Mathlib's irreducibility predicate.

## Statement

`KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV}` quantifies over a field `F : Type u`
with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]`,
`n : ℕ` and a group homomorphism `κ : Fˣ →* Circle`. The topological instances on `GL_n(F)`
(Hausdorff, locally compact, totally disconnected) are the Library theorems
`LocalFieldTopology.generalLinear_t2Space`, `generalLinear_locallyCompactSpace` and
`generalLinear_totallyDisconnectedSpace`, bound with `haveI` inside the statement, as in
`CharacterLocalIntegrabilityStatement`.

The claim: for every complex vector space `V : Type uV`, every
`π : Representation ℂ (GeneralLinear n F) V` with `hπ : IsAdmissible π` and `π.IsIrreducible`,
and every `A : Module.End ℂ V` with `IsKappaIntertwiner κ π A`, there is
`Θ : GeneralLinear n F → ℂ` with `IsTwistedCharacterFunction π hπ A Θ` such that
`∀ᶠ x in nhds g, Θ x = Θ g` for every `g` with `IsRegularSemisimple g`. Since `Θ` is only
determined almost everywhere, the statement asserts the existence of one such function.

The statement does not assume that `κ` is continuous or of finite order. For `n ≥ 1` the
hypotheses force `κ` to be locally constant with `κ^n = 1`: a compact open subgroup fixing a
vector `v` and `A v ≠ 0` lies in the kernel of `κ ∘ det`, and the centre acts by scalars on `π`
(Schur's lemma), so `κ(z)^n A = A` for `z ∈ F^×`. For `n = 0` the group is trivial and the
statement holds for every `κ`. For `κ = 1` and `A = 1` the statement is the Library's
`CharacterLocalIntegrabilityStatement` (Harish-Chandra 1999, Theorem 16.3).

## Sources

- Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
  645 (2010), source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe`
  (PDF page = printed page − 40), 2.7, printed pp. 50–51. Let `G⁰` be the kernel of `κ ∘ det`
  and `π ≅ κπ` irreducible. By Clifford theory `π` is induced from an irreducible smooth
  representation `ρ` of `G⁰`, with `V = ⊕_{x ∈ G⁰\G} π(x⁻¹) W` for a `G⁰`-stable subspace `W`
  on which `G⁰` acts by `ρ`. The operator `B` that is `κ(x)` on `π(x⁻¹) W` is an isomorphism of
  `κπ` onto `π`, every such isomorphism is a multiple of `B`, and
  `tr(π(φ) ∘ B) = Σ_{x ∈ G⁰\G} κ(x) tr ρ^x(φ|_{G⁰})`. From the local integrability of the
  characters of the representations of `G⁰` (Harish-Chandra's work, their [HC], via their [Le])
  they deduce that `φ ↦ tr(π(φ) ∘ B)` is given by a function `Θ^B_π`, locally constant on
  `G_reg`, supported in `G⁰`, with `Θ^B_π(x⁻¹ g x) = κ(x) Θ^B_π(g)`, and locally `L¹` on `G`,
  with `tr(π(φ) ∘ B) = ∫_{G_reg} Θ^B_π φ`. For `A = λB` they set `Θ^A_π = λ Θ^B_π`. The
  statement here is the local integrability and local constancy of `Θ^A_π`; it does not state
  the support in `G⁰` or the `κ`-covariance.
- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (1999), source
  ID `harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15),
  Theorem 16.3, printed p. 75: local integrability of characters of connected reductive groups in
  characteristic zero and their local constancy on the regular set.

## Hypotheses

The hypothesis `[CharZero F]` keeps the statement where Harish-Chandra's theorem applies. In
characteristic zero the Library's regular semisimple set, defined by a separable characteristic
polynomial, is the regular set of Henniart–Lemaire.

Henniart and Lemaire's reference [Le] for the representations of `G⁰` is Lemaire,
*Intégrabilité locale des caractères de `SL_n(D)`*, Pacific J. Math. 222 (2005), 69–132.
Aizenbud, Gourevitch, Kazhdan and Sayag, *On Harish-Chandra's integrability theorem in positive
characteristic*, arXiv:2602.16389 (2026), §1.2.1 and Appendix B, report a flaw in the arguments
of Lemaire's papers of 1996, 2004 and 2005 on local integrability. Those papers are not used as a
proof of this statement; in characteristic zero the local integrability of the characters of
`G⁰` rests on Harish-Chandra's theorem.

## Use

The module `Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingReduction` proves that this
statement implies `KappaTwistedTraceRegularNonvanishingStatement`: some Schwartz–Bruhat function
supported in the regular semisimple set has nonzero twisted trace.
