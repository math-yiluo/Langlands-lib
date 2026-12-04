# Local integrability of characters of `det⁻¹(N) ⊆ GL_n(F)`

The module `Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityStatement`
states, as the proposition `DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV}`,
Harish-Chandra's local integrability theorem for the open subgroups `G_N = det⁻¹(N)` of
`GL_n(F)`, where `F` is a nonarchimedean local field of characteristic zero and `N` is an open
subgroup of finite index in `F^×`. The character of an irreducible admissible representation of
`G_N` is a locally integrable function on `G_N` that is locally constant near every element
that is regular semisimple in `GL_n(F)`. The module states this and does not prove it.

## Notation (Library and Mathlib)

- `GeneralLinear n F` is `GL_n(F)` with the topology of `Langlands.Group.GL.LocalFieldTopology`.
  `GeneralLinear.determinant` is the determinant `GL_n(F) →* F^×`, and
  `GeneralLinear.determinantContinuous` is its continuity.
- `N.comap GeneralLinear.determinant` is the subgroup `G_N = det⁻¹(N)` of `GL_n(F)`. As a type
  it carries the subspace topology, Mathlib's topological-group instance for subgroups, and the
  Hausdorff and totally disconnected instances of subspaces.
- `IsCharacterFunction ρ hρ Θ` (module `Langlands.BaseChange.CharacterFunction`): for every Haar
  measure `μ` on `G_N` (Borel σ-algebra), `Θ` is locally integrable for `μ` and
  `trace ρ(f) = ∫ f Θ dμ` for every Schwartz–Bruhat function `f` on `G_N`. The trace is the
  Library's `Character.distribution μ ρ hρ f`.
- `IsRegularSemisimple g` (module `Langlands.JacquetLanglands.RegularElliptic`): the
  characteristic polynomial of `g ∈ GL_n(F)` is separable. In characteristic zero these are the
  elements of `GL_n(F)` with nonzero Weyl discriminant, Harish-Chandra's `G'`.
- `IsAdmissible ρ`: `ρ` is smooth and has finite-dimensional fixed-vector spaces for open
  subgroups. `Representation.IsIrreducible` is Mathlib's irreducibility predicate.

## Statement

`DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV}` quantifies over a field
`F : Type u` with
`[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]`, over
`n : ℕ`, and over a subgroup `N : Subgroup Fˣ` with `IsOpen (N : Set Fˣ)` and `N.FiniteIndex`.
The topological instances on `GL_n(F)` (Hausdorff, locally compact, totally disconnected) are
the Library theorems `LocalFieldTopology.generalLinear_t2Space`,
`generalLinear_locallyCompactSpace` and `generalLinear_totallyDisconnectedSpace`, bound with
`haveI` inside the statement, as in `CharacterLocalIntegrabilityStatement`. Local compactness of
`G_N` is bound the same way: `G_N` is the preimage of the open set `N` under the continuous
determinant, hence open in the locally compact space `GL_n(F)` (Mathlib's
`IsOpen.locallyCompactSpace`).

The claim: for every complex vector space `V : Type uV` and every
`ρ : Representation ℂ G_N V` with `hρ : IsAdmissible ρ` and `ρ.IsIrreducible`, there is
`Θ : G_N → ℂ` with `IsCharacterFunction ρ hρ Θ` such that `∀ᶠ x in nhds g, Θ x = Θ g` for every
`g ∈ G_N` with `IsRegularSemisimple (g : GL_n(F))`. That is, `Θ` is locally constant near each
element of `G_N` that is regular semisimple in `GL_n(F)`. Since `Θ` is only determined almost
everywhere, the statement asserts the existence of one such function.

For `N = F^×` the group `G_N` is all of `GL_n(F)`, and the statement is the Library's
`CharacterLocalIntegrabilityStatement` transported along the isomorphism `G_N ≅ GL_n(F)`.

## Sources

- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, notes by
  DeBacker and Sally, ULS 16, AMS 1999, source ID
  `harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15; the
  text layer is OCR). Theorem 16.3, printed p. 75 (PDF p. 90), also quoted in the Introduction,
  printed p. 1: for `G` the group of rational points of a connected reductive group over a
  p-adic field of characteristic zero, the character `Θ_π` of an admissible irreducible
  representation `π` is a locally summable function on `G` which is locally constant on the
  regular set `G'`.
- Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
  645 (2010), source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe`
  (PDF page = printed page − 40), 2.7, printed pp. 50–51 (PDF pp. 10–11). For a character `κ`
  of `F^×` of finite order they use the local integrability of the characters of the
  representations of `G⁰ = ker(κ ∘ det)`, which is `G_N` for `N = ker κ`, to obtain the
  `κ`-twisted characters of `GL_n(F)`.

## How the statement follows from Harish-Chandra's theorem

The statement covers every `n : ℕ`. Rank zero is elementary; in positive rank Theorem 16.3 is
applied to a connected reductive group `H` whose group of rational points maps onto `G_N`, and
the character is then descended to `G_N`.

### Rank zero

For `n = 0` the group `GL_0(F)` is trivial, so `G_N` is the trivial group for every `N`. The
characteristic polynomial of its unique element is `1`, which is separable, so that element is
regular semisimple. An admissible representation `ρ` of the trivial group is finite-dimensional
(its space is the space of vectors fixed by the open subgroup `G_N`). Every Haar measure is
`c δ_1` with `c > 0`, and `trace ρ(f) = c f(1) dim V`, so the constant function `dim V` is a
character function of `ρ`, and it is locally constant. Harish-Chandra's theorem is not needed.

### Positive rank: the group `H`

Let `n ≥ 1`. By the existence theorem of local class field theory there is a finite abelian
extension `K/F` with norm group `N_{K/F}(K^×) = N` (for `N = F^×`, take `K = F`). Let `H` be the
algebraic group `GL_n ×_{GL_1} Res_{K/F} GL_1 = {(g, t) : det g = N_{K/F}(t)}`. Because
`n ≥ 1`, the homomorphism `(g, t) ↦ t` from `H` to `Res_{K/F} GL_1` is surjective with kernel
`SL_n`, so `H` is an extension of a torus by `SL_n`. It is connected and reductive, with derived
group `SL_n`. The projection `p : (g, t) ↦ g` maps `H(F)` onto `G_N`; it is a continuous open
surjection (open by the open mapping theorem for σ-compact locally compact groups) with
compact central kernel `Z₀ = {(1, t) : N_{K/F}(t) = 1}`, hence proper. For
`N = F^×` and `K = F`, `p` is the isomorphism `H(F) ≅ GL_n(F) = G_N`.

The Lie algebra of `H` is `sl_n` plus a part on which `Ad` acts trivially, and the same holds
for `gl_n` (scalar matrices). The Weyl discriminant of `(g, t)` in `H` is therefore that of `g`
in `GL_n`: `(g, t)` lies in the regular set `H(F)'` exactly when `g` is regular semisimple in
`GL_n(F)`.

### Positive rank: descent to `G_N`

Let `ρ` be an irreducible admissible representation of `G_N`. Then `ρ ∘ p` is an irreducible
admissible representation of `H(F)`: it is smooth because `p` is continuous, and for a compact
open subgroup `U` of `H(F)` its `U`-fixed vectors are the `p(U)`-fixed vectors of `ρ`, with
`p(U)` compact open because `p` is open. Theorem 16.3 gives a locally integrable function `Θ'`
on `H(F)` representing the character of `ρ ∘ p` and locally constant on `H(F)'`.

- `Z₀` acts trivially in `ρ ∘ p`, so the character distribution of `ρ ∘ p` is invariant under
  translation by `Z₀`. On the open set `H(F)'` a locally constant representative is unique,
  since nonempty open sets have positive Haar measure. Hence `Θ'(h z) = Θ'(h)` for `h ∈ H(F)'`
  and `z ∈ Z₀`.
- Define `Θ(g) = Θ'(h)` for `g = p(h)` regular semisimple, which is well defined by the previous
  point, and `Θ(g) = 0` on the remaining, Haar-null, set of `G_N`. Then `Θ ∘ p = Θ'`
  almost everywhere, and `Θ` is locally constant near each regular semisimple `g = p(h)`, being
  constant on the image under the open map `p` of a neighbourhood of `h` on which `Θ'` is
  constant.
- Pulling back along the proper map `p` sends Schwartz–Bruhat functions (and indicators of
  compact sets) on `G_N` to Schwartz–Bruhat functions (and indicators of compact sets) on
  `H(F)`. For a Haar measure `μ_H` on `H(F)`, the pushforward `p_* μ_H` is a Haar measure on
  `G_N`, and `ρ(f)` for `p_* μ_H` equals `(ρ ∘ p)(f ∘ p)` for `μ_H`. So
  `trace ρ(f) = ∫ (f ∘ p) Θ' dμ_H = ∫ f Θ d(p_* μ_H)`, and `Θ` is locally integrable.
- Every Haar measure on `G_N` is a positive multiple of `p_* μ_H`, and both sides of the trace
  identity scale by the same factor, so the same `Θ` is a character function for every Haar
  measure.

The statement can also be obtained by running Harish-Chandra's or Clozel's method directly for
distributions on `GL_n(F)` invariant under conjugation by `G_N` only.

## Hypotheses

The hypothesis `[CharZero F]` keeps the statement where Harish-Chandra's theorem applies. In
characteristic zero every subgroup of finite index of `F^×` is open, so `IsOpen (N : Set Fˣ)`
is a convenience: it gives the local compactness of `G_N` without an argument.

Henniart and Lemaire cite, for the representations of `G⁰`, Lemaire, *Intégrabilité locale des
caractères de `SL_n(D)`*, Pacific J. Math. 222 (2005), 69–132. Aizenbud, Gourevitch, Kazhdan and
Sayag, *On Harish-Chandra's integrability theorem in positive characteristic*, arXiv:2602.16389
(2026), §1.2.1 and Appendix B, report a flaw in the arguments of Lemaire's papers of 1996, 2004
and 2005 on local integrability. Those papers are not a source for this statement; in
characteristic zero it rests on Harish-Chandra's theorem.

## Use

Clifford theory reduces the local integrability of `κ`-twisted characters of `GL_n(F)`,
`KappaTwistedCharacterLocalIntegrabilityStatement`, to this statement (Henniart–Lemaire 2010,
2.7). For `n ≥ 1` and `κ` locally constant with `κ^n = 1`, the kernel `ker κ` is open of finite
index in `F^×`, and the statement is used for `N = ker κ`, where
`G⁰ = ker(κ ∘ det) = G_N` is an open normal subgroup of finite index in `GL_n(F)`. The
eigenspaces of a normalized intertwiner `A` with `A^n = 1` are irreducible admissible
representations of `G⁰`, and the twisted character is a combination of their characters,
extended by zero off `G⁰`. For `n = 0` the determinant character is trivial for every `κ`, and
the statement is used for `N = F^×`, where `G_N` is the trivial group `GL_0(F)`.
