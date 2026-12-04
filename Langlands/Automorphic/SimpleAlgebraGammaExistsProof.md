# Proof: gamma factors of the irreducible admissible representations of a central simple algebra

Module `Langlands.Automorphic.SimpleAlgebraGammaExistsProof`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. The theorem `simpleAlgebraGammaExists` proves the
proposition `SimpleAlgebraGammaExistsStatement` (module
`Langlands.Automorphic.SimpleAlgebraGammaExistsStatement`, explained on its page).

In words: let `F` be a finite extension of `ℚ_p`, `B` a central simple `F`-algebra of dimension
`n²` with its module topology and Borel σ-algebra, `ψ` a nontrivial unitary additive character of
`F` and `π` an irreducible admissible representation of `Bˣ`. Then there are a nonzero rational
function `gam` of `q^(-s)` and an additive Haar measure on `B` such that `gam` is a
Godement–Jacquet gamma factor (`IsSimpleGammaFactor`) for the functions on `B` that vanish off
`Bˣ` and restrict on `Bˣ` to elements of `biSmoothMatrixCoefficients π`. This is the existence of
gamma factors in Godement–Jacquet (1972), Theorem 3.3, for local fields of characteristic `0`.

| Declaration | Kind | Content |
| --- | --- | --- |
| `simpleAlgebraGammaExists_of_nonsplit` | theorem | `NonsplitSimpleAlgebraGammaExistsStatement → SimpleAlgebraGammaExistsStatement` |
| `simpleAlgebraGammaExists` | theorem | `SimpleAlgebraGammaExistsStatement` |

Both theorems depend on the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## The proof

The proof is a case distinction on whether `B` is split, that is, whether there is an
`F`-algebra isomorphism `B ≃ₐ[F] M_n(F)`. The two cases are the two propositions

* `SplitSimpleAlgebraGammaExistsStatement` (module
  `Langlands.Automorphic.SplitSimpleAlgebraGammaExists`), which is
  `SimpleAlgebraGammaExistsStatement` with the added hypothesis
  `Nonempty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`, and
* `NonsplitSimpleAlgebraGammaExistsStatement` (module
  `Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsStatement`), which is
  `SimpleAlgebraGammaExistsStatement` with the added hypothesis
  `IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`.

In both the added hypothesis comes right after `Module.finrank F.Carrier B = n ^ 2`; every other
hypothesis, the conclusion and the order of the quantifiers are those of
`SimpleAlgebraGammaExistsStatement`.

`simpleAlgebraGammaExists_of_nonsplit` takes a proof `h` of
`NonsplitSimpleAlgebraGammaExistsStatement`. Given `p`, `F`, `TF`, `n`, `B` and the hypotheses
that `B` is central, simple and of dimension `n²`, it applies `by_cases` to
`Nonempty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`.

* If an isomorphism exists, `splitSimpleAlgebraGammaExists` applied to the same data and to the
  isomorphism gives the rest of the statement (the quantifiers over `ψ`, `V`, `π` and the
  conclusion).
* If none exists, `not_nonempty_iff` turns the negation into
  `IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`, and `h` applied to the same data
  gives the rest of the statement.

`simpleAlgebraGammaExists` is `simpleAlgebraGammaExists_of_nonsplit` applied to
`nonsplitSimpleAlgebraGammaExists` (module
`Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsProof`), which proves
`NonsplitSimpleAlgebraGammaExistsStatement`.

The case distinction needs no structure theory: it is the law of the excluded middle for the
existence of an isomorphism. By Wedderburn's theorem `B ≅ M_m(D)` for a central division algebra
`D` over `F` of dimension `d²` with `n = m d`, and `B` is split exactly when `d = 1`.
Godement–Jacquet prove Theorem 3.3 for all central simple algebras at once; here the split case
is reduced to the theory of `GL_n(F)`.

## How the two cases are proved

* `splitSimpleAlgebraGammaExists` transports `π` along an isomorphism `φ : B ≃ₐ[F] M_n(F)` to the
  representation `π ∘ φ⁻¹` of `GL_n(F)`, which is irreducible and admissible, takes the gamma
  factor of `π ∘ φ⁻¹` from the Library's Godement–Jacquet theory for `GL_n(F)`, and carries the
  zeta integrals, the Fourier transform and the Haar measure back to `B`; its page gives the
  details.
* `nonsplitSimpleAlgebraGammaExists` applies the reduction
  `Langlands.GodementJacquet.SimpleAlgebra.Reduction.nonsplitSimpleAlgebraGammaReduction` to three
  theorems: zeta data (`HasSimpleZetaData`: one Haar measure and one nonzero rational `γ` for all
  test functions and coefficients) for absolutely cuspidal representations
  (`nonsplitAbsolutelyCuspidalZetaData`, the analogue of Godement–Jacquet §§4–5), the passage of
  zeta data to representations induced from the maximal parabolic subgroups `P_e` attached to
  idempotents `e ≠ 0, 1` (`idempotentInductionZetaData`, modelled on Theorem 3.4), and the
  embedding of an irreducible admissible representation with nonzero Jacquet module along
  `U_e = 1 + e B (1 − e)` into such an induced representation
  (`idempotentParabolicSubrepresentation`, Proposition 2.12). The reduction argues by strong
  induction on the degree: the two corners `e B e` and `(1 − e) B (1 − e)` of a non-split `B` are
  non-split of smaller degree. Its page gives the details.

## Sources

* R. Godement and H. Jacquet, *Zeta functions of simple algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Theorem 3.3 (pp. 30–31): for an irreducible admissible representation of
  the units of a central simple algebra over a non-archimedean local field, the zeta integrals of
  its coefficients converge on a right half-plane, are rational in `q^(-s)`, and satisfy the
  functional equation with a factor `γ(s, π, ψ)`. Proposition 2.12 (pp. 25–26); Theorem 3.4 and
  its proof (pp. 36–45); Proposition 3.5, Corollary 3.6 and the reduction of Theorem 3.3 to
  absolutely cuspidal representations (pp. 46–47); the absolutely cuspidal case, §§4–5
  (pp. 48–72). Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`; page numbers are printed
  page numbers (printed page = PDF page − 10).
