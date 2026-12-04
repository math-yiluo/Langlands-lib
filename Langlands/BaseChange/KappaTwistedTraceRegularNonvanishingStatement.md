# `κ`-twisted traces are detected by regularly supported test functions

The module `Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingStatement` states, as the
proposition `KappaTwistedTraceRegularNonvanishingStatement.{u, uV}`, that the twisted
distribution `φ ↦ tr(π(φ) ∘ A)` of an irreducible admissible representation `π` of `GL_n(F)`
does not vanish on all Schwartz–Bruhat functions supported in the regular semisimple set. Here
`A` is a nonzero intertwiner from `(κ ∘ det) ⊗ π` to `π` for a character `κ` of `F^×`. The module
states this and does not prove it.

## Notation (Library and Mathlib)

- `IsKappaIntertwiner κ π A` (module `Langlands.BaseChange.KappaLift`): `A ≠ 0` and
  `π(g) ∘ A = κ(det g) · (A ∘ π(g))` for every `g ∈ GL_n(F)`. That is, `A` intertwines
  `(κ ∘ det) ⊗ π` with `π`, the convention of Henniart–Lemaire 2010, 2.6 and 2.7, where `A` is an
  isomorphism from `κπ` onto `π`.
- `twistedDistribution μ π hπ A φ` (module `Langlands.BaseChange.TwistedCharacter.Basic`): the
  trace of the finite-rank operator `π(φ) ∘ A`, where `π(φ) = ∫ φ(g) π(g) dμ(g)`.
- `IsRegularSupported φ` (module `Langlands.BaseChange.OrbitalIntegral`): every `g` with
  `φ g ≠ 0` is regular semisimple. `IsRegularSemisimple g` (module
  `Langlands.JacquetLanglands.RegularElliptic`) says that the characteristic polynomial of `g` is
  separable. In characteristic zero this is the regular set `G_reg` of Henniart–Lemaire.
- `SchwartzBruhat (GeneralLinear n F)` (namespace `Langlands.HarmonicAnalysis`): locally
  constant compactly supported functions `GL_n(F) → ℂ`.
- `IsAdmissible π` means that `π` is smooth and has finite-dimensional fixed-vector spaces for
  open subgroups. `Representation.IsIrreducible` is Mathlib's irreducibility predicate.

## Statement

`KappaTwistedTraceRegularNonvanishingStatement.{u, uV}` quantifies over a field `F : Type u`
with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]`,
`n : ℕ` and a group homomorphism `κ : Fˣ →* Circle`. The statement introduces the instances
`T2Space`, `LocallyCompactSpace` and `TotallyDisconnectedSpace` on `GL_n(F)` (lemmas
`LocalFieldTopology.generalLinear_*`) and the Borel σ-algebra on `GL_n(F)`, as in the Library's
`CharacterLocalIntegrabilityStatement`.

The claim: for every complex vector space `V : Type uV`, every
`π : Representation ℂ (GeneralLinear n F) V` with `hπ : IsAdmissible π` and `π.IsIrreducible`,
every `A : Module.End ℂ V` with `IsKappaIntertwiner κ π A` and every Haar measure `μ` on
`GL_n(F)`, there is `φ : SchwartzBruhat (GeneralLinear n F)` with `IsRegularSupported φ` and
`twistedDistribution μ π hπ A φ ≠ 0`.

The statement does not assume that `κ` is continuous or of finite order. For `n ≥ 1` the
hypotheses force `κ` to be locally constant and of order dividing `n`, as step 1 below shows.
For `n = 0`, `κ ∘ det` is trivial for every `κ`, and the hypotheses impose no condition on `κ`.
For `κ = 1` and `A = 1` the statement is the nonvanishing of the ordinary character of `π` on
the regular set.

## Why it is true (sketch)

Let `G = GL_n(F)` and `χ = κ ∘ det`.

1. *Properties of `κ`, for `n ≥ 1`.* Choose `v ∈ V` with `A v ≠ 0` and a compact open subgroup
   `K₀` fixing `v` and `A v`. For `g ∈ K₀` the intertwining relation gives `A v = χ(g) A v`, so `χ`
   is trivial on `K₀` and `G⁰ = ker χ` is open. The map `t ↦ diag(t, 1, …, 1)` from `F^×` to `G`
   is continuous and has determinant `t`, so the preimage of `G⁰` under it, which is `ker κ`, is
   open: `κ` is locally constant. A scalar `z ∈ F^×` acts on `V` by a nonzero scalar (Schur's
   lemma for irreducible admissible representations), so the intertwining relation at `z` gives
   `κ(z)^n A = χ(z) A = A`, and `κ(z)^n = 1`. So the image of `χ` is finite and `G⁰` has finite
   index. (For `n = 0` the group `G` is trivial and steps 1 to 5 are replaced by the argument
   after them.)
2. *The distribution is not zero.* Let `K ⊆ K₀` be a compact open subgroup with `v ∈ V^K`. The
   operator `A` commutes with `π(K)`, so it preserves `V^K` and the kernel of the averaging
   projection onto `V^K`. The space `V^K` is finite dimensional by admissibility and simple over
   the bi-`K`-invariant Hecke algebra by irreducibility. By density, the operators `π(φ)` for
   bi-`K`-invariant `φ` span `End(V^K)`, and they vanish on the kernel of the projection. So
   `tr(π(φ) ∘ A) = tr(π(φ)|_{V^K} ∘ A|_{V^K})`, which is not zero for a suitable `φ` because
   `A|_{V^K} ≠ 0`.
3. *Character function.* By Henniart–Lemaire 2010, 2.7, the distribution `φ ↦ tr(π(φ) ∘ A)` is
   integration against a locally integrable function `Θ^A_π`. This function is locally
   constant on `G_reg` and vanishes on regular elements outside `G⁰`. Their argument uses
   Clifford theory: `π` is induced from an irreducible representation `ρ` of `G⁰`, and `A` is
   a scalar multiple of the operator that acts by `κ(det x)` on `π(x⁻¹) W`, where `W` is the
   `ρ`-isotypic subspace. On `G⁰ ∩ G_reg`, `Θ^A_π` is the corresponding sum of the characters of
   the conjugates of `ρ`. Henniart and Lemaire take the local integrability and local
   constancy of these characters from Harish-Chandra's work (their [HC] and [Le]). In the
   Library's terms, `Θ^A_π` satisfies `IsTwistedCharacterFunction π hπ A Θ^A_π` (module
   `Langlands.BaseChange.CharacterFunction`). The untwisted case is the Library's proved
   `characterLocalIntegrability` (Harish-Chandra 1999, Theorem 16.3).
4. *A point of nonvanishing.* The complement of `G_reg` has Haar measure zero and `G_reg` is open
   (the Library's proved `regularSemisimpleOpenConull`). If `Θ^A_π` vanished on `G_reg`, the
   distribution would vanish, contradicting step 2. So `Θ^A_π(g) ≠ 0` for some regular
   semisimple `g`.
5. Choose a compact open neighbourhood `U` of `g` in `G_reg` on which `Θ^A_π` is constant. The
   indicator of `U` is regularly supported and has twisted trace `μ(U) Θ^A_π(g) ≠ 0`, because
   every Haar measure gives positive finite mass to `U`.

For `n = 0` the group is trivial and its only element is regular semisimple. `V` is a line and
`A` a nonzero scalar on it, so `φ = 1` works.

## Sources

- Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
  645 (2010), source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe`
  (PDF page = printed page − 40). 2.6, printed p. 50: the definition of a `κ`-lift through
  regularly supported concordant functions. 2.7, printed pp. 50–51: Clifford theory for `π ≅ κπ`,
  the normalized isomorphism `B`, and the twisted character function `Θ^B_π`. That function is
  locally constant on `G_reg`, supported in `G⁰`, satisfies `Θ^B_π(x⁻¹ g x) = κ(x) Θ^B_π(g)`,
  and is locally `L¹` with `tr(π(φ) ∘ B) = ∫_{G_reg} Θ^B_π φ`. For a general isomorphism
  `A = λ B` they set `Θ^A_π = λ Θ^B_π`. 4.10, printed p. 77: the use of a `κ`-lift whose twisted
  character does not vanish identically on `G_reg`.
- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (1999),
  source ID `harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page
  + 15). Theorem 16.3, printed p. 75: local integrability of characters, and their local
  constancy on the regular set, for connected reductive groups in characteristic zero.

## Derived content

Henniart and Lemaire 2010, 2.7 give the twisted character function. In 4.10 they use its
nonvanishing on `G_reg` for the `κ`-lifts they consider. The statement here isolates the
nonvanishing, through steps 2, 4 and 5 above, for every irreducible admissible `π` with a
nonzero `κ`-intertwiner, every character `κ` and every Haar measure. It passes to a test
function: some regularly supported `φ` has nonzero twisted trace.

In the comparison of trace formulas for cyclic automorphic induction, this is the local input
at places where the component over `E` is generic and unitary but not otherwise controlled.
Take the twisted trace of its `κ`-lift (`IsKappaLift`, module `Langlands.BaseChange.KappaLift`)
on such a `φ`. With a matching function on `GL_m(E)` from the Library's
`CyclicInductionRegularTransferStatement`, the defining identity of the lift gives a nonzero
trace of the component on that function (Henniart–Lemaire 2010, 4.10).

The hypothesis `[CharZero F]` keeps the statement where Harish-Chandra's theorem applies.
In characteristic zero the Library's regular semisimple set, defined by a separable
characteristic polynomial, is the regular set of Henniart–Lemaire.
