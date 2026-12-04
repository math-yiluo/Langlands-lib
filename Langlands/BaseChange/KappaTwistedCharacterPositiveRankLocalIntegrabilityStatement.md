# Local integrability of `κ`-twisted characters of `GL_n(F)`

The module `Langlands.BaseChange.KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement` states, as
the proposition `KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, uV}`, that the
`κ`-twisted character of an irreducible admissible representation of `GL_n(F)`, for `n ≥ 1`, is
a locally integrable function that is locally constant near every regular semisimple element. The module
states this and does not prove it.

## Statement

The proposition quantifies over

- a field `F : Type u` with `[ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]`, a natural number `n` with `0 < n` and a group
  homomorphism `κ : Fˣ →* Circle`;
- a complex vector space `V : Type uV`, a representation `π` of `GL_n(F)` on `V` with
  `hπ : IsAdmissible π` and `π.IsIrreducible`;
- an endomorphism `A` of `V` with `IsKappaIntertwiner κ π A` (module
  `Langlands.BaseChange.KappaLift`): `A ≠ 0` and `π(g) ∘ A = κ(det g) · (A ∘ π(g))` for all `g`,
  so that `A` intertwines `(κ ∘ det) ⊗ π` with `π`.

The topological instances on `GL_n(F)` are those of `LocalFieldTopology`
(`generalLinear_t2Space`, `generalLinear_locallyCompactSpace`,
`generalLinear_totallyDisconnectedSpace`), bound with `haveI` inside the statement.

The claim: there is `Θ : GL_n(F) → ℂ` with `IsTwistedCharacterFunction π hπ A Θ` (module
`Langlands.BaseChange.CharacterFunction`: for every Haar measure `μ` on `GL_n(F)`, with the Borel
σ-algebra, `Θ` is locally integrable for `μ` and
`twistedDistribution μ π hπ A φ = tr(π(φ) ∘ A) = ∫ φ Θ dμ` for every Schwartz–Bruhat function
`φ`), such that `∀ᶠ x in nhds δ, Θ x = Θ δ` for every `δ` with `IsRegularSemisimple δ`.

## Source

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
645 (2010), 41–84, source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe`
(PDF page = printed page − 40), 2.7, printed pp. 50–51, in the setting of 1.1, printed p. 41:
`F` is a finite extension of `ℚ_p`, `E/F` a cyclic extension of degree `d`, `κ` a character of
`Fˣ` with kernel `N_{E/F}(Eˣ)`, and `G = GL_n(F)` with `n = md` for an integer `m ≥ 1`; so
`n ≥ 1`. `G⁰` is the kernel of `κ ∘ det`. For an irreducible smooth `π` of
`G = GL_n(F)` isomorphic to `κπ`, Clifford theory writes `π` as induced from an irreducible
representation `ρ` of `G⁰`, and gives an isomorphism `B` of `κπ` onto `π`; every such
isomorphism is a multiple `A = λB`. Then

`tr(π(φ) ∘ B) = ∑_{x ∈ G⁰\G} κ(x) tr(ρ^x(φ|_{G⁰}))`.

By Harish-Chandra's results for `G⁰` (HL cite [HC] and [Le]) each `tr ρ^x` is given on
`G⁰ ∩ G_reg` by a locally constant function. So `φ ↦ tr(π(φ) ∘ B)` is given on the open set
`G_reg` by a locally constant function `Θ^B_π` supported in `G⁰`, which is moreover locally
`L¹` on `G`, with `tr(π(φ) ∘ B) = ∫ Θ^B_π φ dg` an absolutely convergent integral for every
locally constant compactly supported `φ`. HL set `Θ^A_π = λ Θ^B_π`. The Lean statement is this
assertion for `A`, with `Θ` defined on all of `GL_n(F)`; values on the null set
`GL_n(F) \ G_reg` (`regularSemisimpleOpenConull`) do not affect the integrals. The comparison
of the Lean hypotheses on `κ` with the setting of 1.1 is under *Hypotheses* below.

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*, Duke
Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`, 3.9, Theorem and
Corollary, printed pp. 142–143, state the local constancy on `G'` (and the linear
independence used for the uniqueness of `κ`-lifts), citing Harish-Chandra's work in
characteristic zero and an adaptation of Rodier's argument in positive characteristic; the
statement here assumes characteristic zero.

## Hypotheses

- `CharZero F`: Harish-Chandra's local integrability theorem is a characteristic-zero result,
  and HL take `F` to be a finite extension of `ℚ_p`.
- `0 < n`: the rank range of HL (1.1). The proposition is only used at positive rank (by
  `InducedKappaTwistedCharacterNonvanishingFromInputsStatement`, whose target has `0 < n`).
- `κ` is any group homomorphism `Fˣ →* Circle`; no continuity or finiteness is assumed. Suppose
  an irreducible admissible `π` has a nonzero `κ`-intertwiner `A`. Choose `v` with `A v ≠ 0`.
  By smoothness some compact open subgroup `K` fixes both `v` and `A v`, and `κ(det k) = 1` for
  every `k ∈ K` (the theorem `character_eq_one_of_fixes`, module
  `Langlands.BaseChange.TwistedCharacter.CharacterTwistTestValues`). Since `n ≥ 1`, the
  continuous homomorphism `t ↦ diag(t, 1, …, 1)` from `Fˣ` to `GL_n(F)` is a section of the
  determinant, and the preimage of `K` under it is an open subgroup of `Fˣ` on which `κ` is
  trivial; so `ker κ` is open and `κ` is continuous. Comparing central characters
  (`π(a·1) ∘ A = κ(aⁿ) · (A ∘ π(a·1))` with `π(a·1)` a scalar) gives `κ(a)^n = 1` for `a ∈ Fˣ`,
  so `κ` has finite order `d` dividing `n`. By local class field theory `ker κ = N_{E/F}(Eˣ)`
  for a cyclic extension `E/F` of degree `d`, and `n = md` with `m ≥ 1`: this is the setting of
  HL 1.1, and `G⁰ = ker(κ ∘ det)` is an open normal subgroup of `G` with finite cyclic quotient,
  which is all that the argument of 2.7 uses. For other `κ` the hypothesis
  `IsKappaIntertwiner κ π A` cannot hold for irreducible `π`.
- The statement quantifies over every nonzero `κ`-intertwiner `A`. For irreducible `π`, `A` is
  unique up to a nonzero scalar (HL 2.7), and `IsTwistedCharacterFunction.smul` transports `Θ`
  to `a • A`.
- `π` is admissible, as the Library's twisted distributions require; irreducible smooth
  representations of `GL_n(F)` are admissible.

## Relation to other statements

`TwistedCharacterLocalIntegrabilityStatement` is the analogous statement for the twist by an
automorphism `σ` of a cyclic algebra `E`; this statement is for the twist by the character
`κ ∘ det`. It is used, with `InducedKappaTwistedTraceDecompositionStatement`, in
`InducedKappaTwistedCharacterNonvanishingFromInputsStatement` (module
`Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingReduction`).
