# Intertwiners of a unitary representation of `GL_n(ℂ)` with its twist by an involution

Module `Langlands.Representation.RealReductive.TwistedIntertwinerScalarStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`TwistedIntertwinerScalarStatement n`, and does not prove it. It is the item S11.3 of the
design note `notes/representation/real-reductive-groups-design.md` (WP11). It uses the
vocabulary of the module `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` (namespace
`Langlands.Shimura.ClozelRealPlace`): `MatrixAlgebra n = Unit → M_n(ℂ)`,
`ComplexGroup n = GL_n(ℂ)`, and `ComplexGroupRepresentation n`, a unitary topologically
irreducible representation of `GL_n(ℂ)` on a Hilbert space (with a Lie algebra action that
the statement does not use).

## Statement

Let `σ : AlgebraInvolution ℝ (MatrixAlgebra n)` be any involution of `M_n(ℂ)` and
`θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), an automorphism of `GL_n(ℂ)` with `θ² = 1`. Let `P` be a
`ComplexGroupRepresentation n`. Call a bounded operator `A` on `P.Space` an *intertwiner*
if `A ∘ P(g) = P(θ g) ∘ A` for all `g`. This is the condition on `A` in
`HasTwistedTracesOfWeight`. If some intertwiner is nonzero, then there is an intertwiner `I`
with `I ∘ I = 1` such that every intertwiner `A` is `c • I` for some `c ∈ ℂ`.

The claim holds for every real-linear algebra involution `σ` (an anti-automorphism of
`M_n(ℂ)` of square `1`). Examples are the transpose, which fixes `i · 1`, and the involutions
`σ(X) = J X* J` (`J` Hermitian) of Clozel's descent, which send `i · 1` to `-i · 1`. The
design note's S11.3 entry has this scope. It is wider than the signature scope of the
other WP11 items, because the argument uses only Schur's lemma and `θ² = 1`. The operator `I` is unique up to sign:
if `I'` is another one, `I' = c I` with `c² = 1`. An intertwiner `A = c I` is nonzero exactly
when `c ≠ 0`.

## Sources

- Wallach, *Real reductive groups I*, Academic Press (1988), 1.2.1, Lemma, printed
  pp. 20–21 (Schur's lemma): for an irreducible unitary representation `(π, H)` of a
  topological group `G`, `Hom_G(H, H) = ℂ I`. The proof writes `T = (T + T*)/2 + i (T − T*)/2i`
  (`T*` intertwines as well) and shows with the spectral theorem that a self-adjoint
  intertwining operator is a scalar.
- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.2, printed p. 110. For the
  `θ`-stable representation `π` and the finite-dimensional `ξ`, Clozel fixes intertwiners
  `I_θ` of `π` with `π ∘ θ`, and `θ_ξ` of `ξ` with `ξ ∘ θ`, of square `1`. By Schur's lemma
  they exist and are unique up to sign.

## Derivation

Let `A ≠ 0` be an intertwiner. `P ∘ θ` is again unitary and topologically irreducible,
because `θ` is a bijective homomorphism.

- **`A` is a multiple of a unitary intertwiner.** Taking adjoints in
  `A P(g) = P(θ g) A` and using `P(g)* = P(g⁻¹)` gives `A* P(θ h) = P(h) A*` for all `h`. Hence
  `A* A` commutes with every `P(g)` and `A A*` with every `P(θ g)`. By Schur's lemma for `P`
  and for `P ∘ θ`, `A* A = λ` and `A A* = μ` are scalars, with `λ > 0` since `A ≠ 0`; and
  `λ A = A A* A = μ A` gives `μ = λ`. So `U = λ^{-1/2} A` is a unitary intertwiner.
- **Normalization.** `U² P(g) = U P(θ g) U = P(θ² g) U² = P(g) U²`, so `U² = ν` is a scalar
  by Schur's lemma, with `|ν| = 1`. For a square root `ν^{1/2}`, `I = ν^{-1/2} U` is an
  intertwiner with `I² = 1`.
- **All intertwiners.** For an intertwiner `B`, `I⁻¹ B = I B` commutes with every `P(g)`:
  `I B P(g) = I P(θ g) B = P(θ² g) I B`. By Schur's lemma `I B = c`, so `B = c I`.

## Use

S11.3 is one of the inputs of `HasTwistedTracesOfWeight` in the derivation of
`Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair` and `CompactPlacePair` (design note,
§5.5–5.6). For a unitary irreducible `Π` and a nonzero intertwiner `A` of `Π` with `Π ∘ θ`,
it writes `A = a I` with `a ≠ 0` and `I² = 1`. The Lefschetz identity of
`TwistedEulerPoincareFunctionStatement` (stated for intertwiners of square `1`) then gives
`tr(Π(φ) A) = a · ep(θ, Π ⊗ F; I, θ_F)`.
