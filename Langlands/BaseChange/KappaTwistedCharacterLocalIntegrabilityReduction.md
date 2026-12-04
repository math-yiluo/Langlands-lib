# `κ`-twisted local integrability from characters of `det⁻¹(N)`

The module `Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction` defines the
implication

`KappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimageStatement.{u, uV} :=
  DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV} →
    KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV}`

and proves it as `kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage`. It also proves
the generic normalization lemma `exists_smul_pow_eq_one_of_twist`.

- The premise (module `Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityStatement`)
  covers every nonarchimedean local field `F` of characteristic zero, every `n` and every open
  subgroup `N` of finite index in `F^×`. It says that the character of every irreducible
  admissible representation of `det⁻¹(N) ⊆ GL_n(F)` is a locally integrable function, locally
  constant near the elements that are regular semisimple in `GL_n(F)`.
- The conclusion (module `Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityStatement`)
  covers every such `F`, every `n` and every character `κ : F^× →* Circle`, with no continuity or
  finite-order assumption. For an irreducible admissible `π` of `GL_n(F)` and a nonzero `A` with
  `π(g) ∘ A = κ(det g) · (A ∘ π(g))`, it says that the twisted character `φ ↦ tr(π(φ) ∘ A)` is a
  locally integrable function, locally constant near every regular semisimple element.

The two universe parameters of premise and conclusion agree: `F : Type u` and the representation
spaces `V : Type uV`.

## `exists_smul_pow_eq_one_of_twist`

Let `ρ` be an irreducible admissible representation of a locally profinite group `G`, `A ≠ 0`
with `ρ(g) ∘ A = c(g) · (A ∘ ρ(g))`, and `c(g)^e = 1` for all `g`, with `e > 0`. Then there is
`a ≠ 0` with `(a⁻¹ A)^e = 1`.

Proof: `ρ(g) ∘ A^e = c(g)^e (A^e ∘ ρ(g)) = A^e ∘ ρ(g)`, so `A^e` is an intertwiner and by
Schur's lemma for admissible irreducible representations (Library's
`exists_eq_smul_of_isAdmissible`, with compact open subgroups from
`Hecke.TestFunction.commonCompactOpenBiInvariance`) `A^e = b · 1`. If `b = 0`, then `ker A` is
`G`-stable, since `A(ρ(g) w) = c(g)⁻¹ ρ(g)(A w)`. It is not `V` because `A ≠ 0`. By
irreducibility it is `0`, so `A` and `A^e = 0` are injective, which forces `V = 0` and
contradicts `A ≠ 0`. So `b ≠ 0`. Take `a` with `a^e = b`.

## Proof of the implication

Fix `F`, `n`, `κ`, `π`, `A`, and let `c(g) = κ(det g) ∈ ℂ`. First a common step for any open
subgroup `N` of finite index in `F^×` and any `e > 0` with `c(g)^e = 1` and
`c(g) = 1 ↔ det g ∈ N`. Normalize `A = a · B` with `B^e = 1`
(`exists_smul_pow_eq_one_of_twist`). `B` satisfies the same intertwining relation. Apply
`exists_isTwistedCharacterFunction_of_openSubgroup` (module
`Langlands.BaseChange.OpenSubgroupCliffordCharacter`) to the open subgroup `det⁻¹(N)`, with
`R = IsRegularSemisimple`. Its hypothesis on the characters of `det⁻¹(N)` is the premise for this
`N`. This gives a twisted character function `Θ_B`, and `a Θ_B` works for `A`
(`IsTwistedCharacterFunction.smul`).

- `n = 0`: `GL_0(F)` is trivial, so `det g = 1` and `c = 1`. Take `N = F^×` and `e = 1`.
- `n ≥ 1`: take `N = ker κ` and `e = n`.
  - `κ^n = 1`: for `t ∈ F^×`, the scalar matrix `t · 1` is central. By Schur's lemma, `π(t · 1)`
    is a scalar `σ`, and `σ ≠ 0` because `π(t · 1)` is invertible. Evaluating the intertwining
    relation at `t · 1` on a vector `v` with `A v ≠ 0` gives `σ A v = κ(t^n) σ A v`, since
    `det(t · 1) = t^n` (Mathlib's `Matrix.GeneralLinearGroup.det_scalar`). So `κ(t)^n = 1`, and
    `c(g)^n = 1`.
  - `ker κ` is open: let `U` be the intersection of open subgroups fixing `v` and `A v`. For
    `k ∈ U`, the relation gives `A v = c(k) A v`, so `c = 1` on `U`. The map
    `d(t) = diag(t, 1, …, 1)` is a continuous homomorphism `F^× → GL_n(F)` with `det d(t) = t`
    (Library's `GeneralLinear.Iwasawa.diagonalUnits` and `GeneralLinear.continuous_diagonalUnits`).
    So `d⁻¹(U)` is a neighbourhood of `1` contained in `ker κ`, and a subgroup that is a
    neighbourhood of `1` is open.
  - `ker κ` has finite index: the image of `κ` consists of `n`-th roots of unity, a finite set
    (Mathlib's `Subgroup.finiteIndex_ker`).
  - `c(g) = 1 ↔ det g ∈ ker κ` holds because the inclusion of the circle in `ℂ` is injective.

## Sources

- Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
  645 (2010), source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe` (PDF
  page = printed page − 40), 2.6–2.7, printed pp. 50–51. For an irreducible `π` with `π ≅ κπ`,
  `κ` of finite order, they decompose `π` restricted to `G⁰ = ker(κ ∘ det)` by Clifford theory. They
  normalize the isomorphism `A = λB`, with `B` acting by roots of unity on the summands. They
  then obtain the twisted character function from the local integrability of the characters of
  `G⁰`. The proof here follows this route. Their `κ` is a character of finite order. Here `κ`
  is arbitrary: for `n ≥ 1`, the existence of `A` forces `κ^n = 1` and `ker κ` open, as shown
  above.
- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (1999), source
  ID `harish-chandra-1999-admissible-invariant-distributions`, Theorem 16.3, printed p. 75. It is
  the source of the premise, as explained on the page of
  `DeterminantPreimageCharacterLocalIntegrabilityStatement`.

## Hypotheses

The premise is used only through its instance `N = ker κ` (or `N = F^×` for `n = 0`). Henniart
and Lemaire cite Lemaire's 2005 paper for the characters of `G⁰`. That paper is not used here.
Aizenbud, Gourevitch, Kazhdan and Sayag, arXiv:2602.16389 (2026), §1.2.1 and Appendix B, report
a flaw in Lemaire's arguments of 1996, 2004 and 2005 on local integrability. The premise rests on
Harish-Chandra's theorem in characteristic zero.
