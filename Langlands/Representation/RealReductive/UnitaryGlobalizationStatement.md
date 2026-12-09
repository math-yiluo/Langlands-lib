# Unitary globalization of infinitesimally unitary admissible modules

Module `Langlands.Representation.RealReductive.UnitaryGlobalizationStatement`. It states
`Langlands.RealReductive.UnitaryGlobalizationStatement` and does not prove it.

## Setting

`R : RealReductiveGroup 𝔸 G` is a linear real reductive group, `K = R.maximalCompact`,
`𝔤 = R.lieAlgebra` and `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`. A `(𝔤_ℂ, K)`-module is a pair
`(ρ, π)` on a complex vector space `V` with `R.IsGKModule ρ π`, the module condition for the pair
`R.harishChandraPair` (module `HarishChandraModule`).

Definitions of this module:

- `IsFinitelyGeneratedGKModule ρ π`: some finite set of vectors lies in no proper subspace
  stable under every `ρ(k)` and every `π(Y)`.
- `IsUnitaryGlobalization R ρ π b H e`, for a `HilbertRepresentation` `H` of `G` and a linear
  isomorphism `e : V ≃ harishChandraSpace R H.toFrechet` onto the smooth `K`-finite vectors of
  `H`: `H` is unitary (`HilbertRepresentation.IsUnitary`), `e(ρ(k) x) = H(k) e(x)`,
  `e(π(1 ⊗ Y) x) = dH(Y) e(x)` with `dH(Y)` the derivative `lieDerivativeFrechet R H.toFrechet Y`,
  and `⟪e x, e y⟫ = b(x, y)`. Both the form `b` (`InvariantPositiveForm.inner`, from Mathlib's
  `InnerProductSpace.Core`) and the inner product of `H` are conjugate-linear in the first
  argument.

## The statement

For every `R`, every `(𝔤_ℂ, K)`-module `(ρ, π)` on `V` that is admissible
(`Langlands.Archimedean.IsAdmissibleGKModule ρ`) and finitely generated, and every positive
definite `K`-invariant Hermitian form `b : Langlands.InvariantPositiveForm ρ` with
`b(π(1 ⊗ Y) x, y) + b(x, π(1 ⊗ Y) y) = 0` for all `Y ∈ 𝔤` and `x, y ∈ V`:

- **Existence.** There is a unitary globalization `(H, e)` of `(ρ, π, b)`.
- **Uniqueness.** For any two unitary globalizations `(H₁, e₁)` and `(H₂, e₂)` there is a
  linear isometric isomorphism `U : H₁ → H₂` with `U H₁(g) = H₂(g) U` for every `g ∈ G` and
  `U(e₁ x) = e₂ x` for every `x ∈ V`.

The skewness hypothesis is the condition of `R.harishChandraPair.IsUnitarizable ρ π` for the
form `b`, since the real form of `R.harishChandraPair` is the set of the `1 ⊗ Y`, `Y ∈ 𝔤`.

## Choices of formulation

- The design note lists the existence conclusion with actions `(ρ_H, dH)` on the Harish-Chandra
  space satisfying `IsHarishChandraModuleOf R H.toFrechet ρ_H dH` and an `e` intertwining `(ρ, π)`
  with them. `IsUnitaryGlobalization` asks instead that `e` carry `ρ(k)` to the restriction of
  `H(k)` and `π(1 ⊗ Y)` to the derivative along `Y`. The two are equivalent: given `e`, the
  transported actions `e ρ e⁻¹` and `e π e⁻¹` satisfy `IsHarishChandraModuleOf` because
  `(ρ, π)` satisfies `R.IsGKModule`; conversely the first two clauses of
  `IsHarishChandraModuleOf` give the two relations here.
- `e` is onto the whole Harish-Chandra space `V_K ∩ V^∞` of `H`. For the completion of
  `(V, b)` this holds by admissibility: each `K`-isotypic component of the completion is the
  closure of the finite-dimensional isotypic component of `V`, so the `K`-finite vectors of the
  completion are the vectors of `V`, and these are smooth.
- The Hilbert space of `H` lies in the universe of `V`, which contains the completion of
  `(V, b)`.

## Mathematical content

Existence goes back to Harish-Chandra 1953, Theorem 9 (see Sources). Wallach 1988, Theorem
6.A.4.2 (printed pp. 221–224),
proves it for connected `G`: if `V` carries a `(𝔤, K)`-invariant pre-Hilbert structure and is
admissible and finitely generated, there is a unitary representation `(π, H)` of `G` with `H_K`
isomorphic to `V`. In the proof `H` is the completion of `V`, `V` may be taken irreducible
(finite length and orthogonal complements), the series `A(X) v = ∑ Xⁿ v / n!` converges for small
`X` by Lemma 6.A.4.1 (printed pp. 220–221), the `A(X)` are isometric and extend to `H`, they
generate `π` near `1`, `π(k) v = k v` for `k ∈ K`, and `d/dt π(exp tX) v = X v` at `t = 0`. So
the identification of `H_K` with `V` is isometric and matches the derivatives, as
`IsUnitaryGlobalization` requires. For `G` with several components the real reductive groups
design note (`notes/representation/real-reductive-groups-design.md`, item S2.11) outlines the
passage from `G⁰` to `G = K G⁰`, which uses the determination of coefficients
(`AnalyticMatrixCoefficientStatement`, item S2.10 (b)).

Uniqueness: the closure of `e₂ ∘ e₁⁻¹` is unitary, since both `e_i` are isometric for `b` and
the smooth `K`-finite vectors are dense in each `H_i`; it is `K`-equivariant, and the
determination of coefficients (`AnalyticMatrixCoefficientStatement` (b)) applied to `H₁`, `H₂`,
`X = e₁ V` (whose vectors are `Z(𝔤_ℂ)`-finite, a finitely generated admissible module having
finite length), `T = e₂ ∘ e₁⁻¹` and the functionals `⟪e₂ w, U ·⟫`, `⟪e₂ w, ·⟫` gives `U H₁(x) = H₂(x) U` on
`e₁ V`, hence everywhere. This is the argument of Wallach 1988, Theorem 3.4.11 (printed
pp. 85–86) for irreducible unitary representations, without the irreducibility, since here the
isomorphism of Harish-Chandra modules is given and isometric.

For irreducible `V` two invariant positive forms are proportional (Schur's lemma, Wallach 1988,
Lemma 3.3.2), so the unitary representation is then unique up to unitary equivalence.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Pure and Applied Mathematics 132, Academic Press,
  1988: Lemma 6.A.4.1 and Theorem 6.A.4.2 with its proof, printed pp. 220–224; Theorem 3.4.11
  and its proof, printed pp. 85–86.
- Harish-Chandra, *Representations of a semisimple Lie group on a Banach space I*, Trans. Amer.
  Math. Soc. 75 (1953): Theorem 9, printed p. 233, the historical existence result (a quasi-simple
  irreducible representation of a connected semisimple group on a Banach space that is
  infinitesimally unitary is infinitesimally equivalent to a unitary representation on a Hilbert
  space, unique up to equivalence and irreducible); Theorem 8, printed pp. 231–232, the historical
  uniqueness result (two irreducible unitary representations are equivalent if and only if they
  are infinitesimally equivalent). Wallach's reference at 6.A.4.2 is to p. 231 of this paper. The
  formulation stated here, starting from an admissible finitely generated algebraic module with an
  invariant form, is Wallach's.
