# Proof of `TwistedIntertwinerScalarStatement`

Module: `Langlands.Representation.RealReductive.TwistedIntertwinerScalarProof`, namespace
`Langlands.RealReductive`.

`twistedIntertwinerScalar (n : ℕ) : TwistedIntertwinerScalarStatement n` proves the statement
of `Langlands.Representation.RealReductive.TwistedIntertwinerScalarStatement` for every `n`,
with no further hypothesis: for every real-linear algebra involution `σ` of `M_n(ℂ)`, with
`θ = σ.inverseUnits` (`θ(g) = σ(g)⁻¹`), and every `P : ComplexGroupRepresentation n`, if some
nonzero bounded `A` satisfies `A ∘ P(g) = P(θ g) ∘ A` for all `g`, then there is such an
operator `I` with `I ∘ I = 1`, and every bounded operator with this intertwining property is
`c • I` for some `c ∈ ℂ`.

Call a bounded operator `A` on `P.Space` an *intertwiner* if `A ∘ P(g) = P(θ g) ∘ A` for all
`g ∈ GL_n(ℂ)`.

## Input from the Library

The one analytic input is Schur's lemma for unitary representations,
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`
(`Langlands.Representation.Archimedean.UnitaryCommutant`): a bounded operator commuting with
every operator of a topologically irreducible unitary representation of a group on a complex
Hilbert space is a scalar multiple of the identity. It applies to `P.action` with the fields
`P.unitary` and `P.irreducible` of `ComplexGroupRepresentation`; it does not need continuity of
the action. The Lie algebra action of `ComplexGroupRepresentation` is not used.

## The proof

1. **`θ` is an involution** (`inverseUnits_inverseUnits`). `σ.inverseUnits` is the
   multiplicative equivalence `g ↦ σ(g⁻¹)` of `GL_n(ℂ)` whose inverse map is the same function,
   so `θ(θ g) = g`.
2. **Composites of intertwiners commute with `P`** (`comp_commute_of_twistedIntertwiners`).
   For intertwiners `B` and `C`,
   `B C P(g) = B P(θ g) C = P(θ(θ g)) B C = P(g) B C`.
3. **A nonzero intertwiner is injective** (`injective_of_twistedIntertwiner`). The kernel of an
   intertwiner `A` is closed, and it is invariant under `P`: if `A w = 0` then
   `A P(g) w = P(θ g) A w = 0`. By topological irreducibility of `P` the kernel is `0` or the
   whole space, and it is not the whole space when `A ≠ 0`. This step uses irreducibility
   directly; no adjoint of `A` is formed.
4. **`A ∘ A = c` with `c ≠ 0`** (in `twistedIntertwinerScalar`). Let `A ≠ 0` be the given
   intertwiner. By step 2 and Schur's lemma, `A ∘ A = c • 1` for some `c ∈ ℂ`. If `c = 0`, then
   `A (A x) = 0` for every `x`, so `A x = 0` by step 3, and `A = 0`, a contradiction.
5. **Normalization.** Let `s = c^{1/2}` (the principal complex power, with
   `s² = c` by `Complex.cpow_nat_inv_pow`); `s ≠ 0`. Put `I = s⁻¹ • A`. It is an intertwiner,
   and `I ∘ I = s⁻² • (A ∘ A) = (c / s²) • 1 = 1`.
6. **Every intertwiner is a multiple of `I`.** Let `B` be an intertwiner. By step 2 and
   Schur's lemma, `A ∘ B = d • 1` for some `d ∈ ℂ`. Then
   `c • B = (A ∘ A) ∘ B = A ∘ (A ∘ B) = d • A`, so `B = (c⁻¹ d) • A = (c⁻¹ d s) • I`.

## Correspondence with the sources

- Wallach, *Real Reductive Groups I*, Academic Press (1988), 1.2.1, Lemma, printed pp. 20–21
  (PDF pp. 40–41): for an irreducible unitary representation `(π, H)` of a topological group,
  `Hom_G(H, H) = ℂ I`. Wallach reduces to self-adjoint intertwiners via
  `T = (T + T*)/2 + i (T − T*)/2i` and applies the spectral theorem. The Library's
  `exists_eq_scalar_of_unitary_commute` follows the same reduction, with the continuous
  functional calculus of Mathlib in place of spectral projections.
- Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), printed p. 110 (PDF p. 15): Clozel fixes an operator
  `θ_ξ` intertwining `ξ` and `ξ ∘ θ` with `θ_ξ² = 1`, says that its existence follows from
  Schur's lemma, which also gives its uniqueness up to sign, and fixes likewise an
  intertwiner `I_θ` of the `θ`-stable representation with its twist, of square `1`. The proof
  here supplies this argument for unitary irreducible representations of `GL_n(ℂ)`.

The derivation in the statement's Markdown first makes `A` unitary up to a scalar by Schur's
lemma applied to `A* A` and `A A*`. The Lean proof does not need that step: injectivity of `A`
(step 3) comes from irreducibility alone, and it is all that is needed to see `c ≠ 0`.
