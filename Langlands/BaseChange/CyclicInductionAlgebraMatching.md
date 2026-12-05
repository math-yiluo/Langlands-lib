# Restriction of scalars over an algebra and weighted matching of orbital integrals

The module `Langlands.BaseChange.CyclicInductionAlgebraMatching` extends two notions of the
module `Langlands.BaseChange.CyclicInductionTransfer` from a field extension `E/F` to a
commutative `F`-algebra `E` with a finite basis: the embedding of `GL_m(E)` in `GL_{md}(F)`
defined by an `F`-basis of `E`, and the matching of orbital integrals of Henniart–Herb for
automorphic induction. The motivating case is a cyclic extension `L/K` of number fields of
degree `d` and a place `i` of `K`: then `E_i = K_i ⊗_K L` is a field when `i` has one place
of `L` above it, and a product of copies of `K_i` when `i` splits, and Henniart–Herb define
matching at every place with the same formula (7.5, printed p. 166). The module defines
four objects and proves two comparison theorems with the field case.

## Definitions

Let `F` be a commutative ring, `E` a commutative `F`-algebra, `b : Module.Basis (Fin d) F E`
and `m : ℕ`.

- `algebraRestrictionMatrixAlgHom b m : Matrix (Fin m) (Fin m) E →ₐ[F]
  Matrix (Fin (m * d)) (Fin (m * d)) F`. The block in position `(i, j)` of the image of a
  matrix `A` is the matrix `Algebra.leftMulMatrix b (A i j)` of multiplication by `A i j` in
  the basis `b`, and the pair `(i, k) ∈ Fin m × Fin d` is read as the index
  `finProdFinEquiv (i, k)` of `Fin (m * d)`. It is the composite of `mapMatrix` of
  `Algebra.leftMulMatrix b`, `Matrix.compAlgEquiv` (blocks to one matrix) and
  `Matrix.reindexAlgEquiv` along `finProdFinEquiv`. In other words, `A` acts `E`-linearly on
  `E^m`, and its image is the matrix of the same map on `F^{md}`, where `E^m` is identified
  with `F^{md}` through `b`. The formula is that of `restrictionMatrixAlgHom` in
  `Langlands.BaseChange.CyclicInductionTransfer`, which requires `E` to be a field.
- `algebraRestrictionEmbedding b m : GeneralLinear m E →* GeneralLinear (m * d) F` is the map
  of units of `algebraRestrictionMatrixAlgHom b m` (`Units.map`). For a field `E` it is the
  embedding of `H = GL_m(E)` in `G = GL_{md}(F)` of Henniart–Herb 3.1 (printed p. 139).

For the matching conditions, `F` is a topological field and `E` a topological commutative
ring, both topological rings, and `GL_{md}(F)` and `GL_m(E)` carry Borel σ-algebras (instance
arguments). The data are an arbitrary monoid homomorphism
`ι : GeneralLinear m E →* GeneralLinear (m * d) F`, a homomorphism
`ω : GeneralLinear (m * d) F →* Circle`, a function `Δ : GeneralLinear m E → ℂ`, measures `μG`
on `GL_{md}(F)` and `μH` on `GL_m(E)`, and functions `φ : GL_{md}(F) → ℂ` and
`f : GL_m(E) → ℂ`.

- `WeightedTransferMatchAt ι ω Δ μG μH φ f γ`, for `γ ∈ GL_m(E)`, says: for every
  right-invariant Haar measure `μTH` on the centralizer `H_γ` of `γ` in `GL_m(E)` (written
  `twistedCentralizer (MonoidHom.id _) γ`), every right-invariant Haar measure `μTG` on the
  centralizer `G_{ι γ}` of `ι γ` in `GL_{md}(F)` (`glCentralizer (ι γ)`), and all measures `νH`
  on `H_γ \ GL_m(E)` and `νG` on `G_{ι γ} \ GL_{md}(F)` that are compatible quotient
  measures (`IsCompatible`, module `Langlands.QuotientIntegration`) of `μH` by `μTH` and of
  `μG` by `μTG`, if the images of `μTH` under `t ↦ ι t` and of `μTG` under the inclusion are
  the same measure on `GL_{md}(F)`, then

  `Δ(γ) · Λ^G_ω(φ, ι γ) = Λ^H(f, γ)`.

  Here `Λ^H(f, γ) = orbitalIntegral γ νH f = ∫_{H_γ \ H} f(h⁻¹ γ h) dνH(h)`
  (module `Langlands.TraceFormula.TwistedOrbital`), and `Λ^G_ω(φ, ι γ)` is
  `weightedOrbitalIntegral ω (ι γ) h νG φ = ∫_{G_{ι γ} \ G} ω(g) φ(g⁻¹ (ι γ) g) dνG(g)`
  (module `Langlands.TraceFormula.AbstractSimpleWeightedStatement`) when `ω` is trivial on
  `G_{ι γ}` (proof `h`), and `0` otherwise. Both integrals are Bochner integrals, equal to `0`
  when the integrand is not integrable.
- `AreWeightedTransferMatching ι ω Δ μG μH φ f` says that `WeightedTransferMatchAt` holds at
  every `γ ∈ GL_m(E)` such that `ι γ` is regular semisimple in `GL_{md}(F)`
  (`IsRegularSemisimple`: separable characteristic polynomial, module
  `Langlands.JacquetLanglands.RegularElliptic`).

No measure is normalized inside a definition: the measures on the centralizers are
quantified, as in `KappaMatchAt`, and only required to correspond under `ι`. The definitions
put no condition on `ι`, and for an arbitrary `ι` the centralizer `H_γ` need not be
commutative when `ι γ` is regular semisimple: for `F = E = ℝ`, `m = 2`, `d = 1`,
`ι(h) = diag(det h, 1)` and `γ = 2 I₂`, `ι γ = diag(4, 1)` is regular semisimple while
`H_γ = GL_2(ℝ)`. For the restriction-of-scalars embedding `ι = algebraRestrictionEmbedding b m`
the situation is that of Henniart–Herb 3.4 and 7.5: `ι` is injective, the centralizer of a
regular semisimple `ι γ` in `GL_{md}(F)` is the commutative group of units of the
`F`-algebra `F[ι γ]`, which commutes with the image of `E` and so lies in `ι(GL_m(E))`, and
`ι` maps `H_γ` onto it. Both centralizers are then commutative, and left and right Haar
measures agree on them.

## Theorems

- `algebraRestrictionEmbedding_eq_restrictionEmbedding b m` (for a field `F` and a field `E`):
  `algebraRestrictionEmbedding b m = restrictionEmbedding b m`. The proof is `rfl`: the two
  definitions are the same term.
- `areWeightedTransferMatching_iff_areKappaMatching b κ σ₀ e₀ μG μH φ f` (for a
  nonarchimedean local field `F` and a field `E` that is a topological ring):
  `AreWeightedTransferMatching (restrictionEmbedding b m) (κ.comp GeneralLinear.determinant)
  (inductionTransferFactor b κ σ₀ e₀) μG μH φ f ↔ AreKappaMatching b κ σ₀ e₀ μG μH φ f`. The
  proof is `Iff.rfl`: `kappaOrbitalIntegral κ γ ν φ` is by definition the weighted orbital
  integral for `κ ∘ det` when `κ ∘ det` is trivial on the centralizer and `0` otherwise, so
  the two conditions unfold to the same proposition. So `AreWeightedTransferMatching` with
  `ι = restrictionEmbedding b m`, `ω = κ ∘ det` and `Δ = inductionTransferFactor b κ σ₀ e₀` is
  Henniart–Herb's matching of orbital integrals (3.6, printed p. 141) for a field `E`.

## Sources

G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Mathematical Journal 78 (1995), 131–192 (registered source
`henniart-herb-1995-induction`; printed page = PDF page + 130).

- 3.1 (printed p. 139): for a field extension `E/F` of degree `d` and an `F`-basis of `E`,
  `H = GL_m(E)` is embedded in `G = GL_{md}(F)` by restriction of scalars.
- 3.4 (printed p. 140): `Λ^H(f, γ)` is the orbital integral on `H`, and `Λ^G(φ, γ)` the
  orbital integral on `G` weighted by `κ ∘ det` when `κ ∘ det` is trivial on the centralizer
  `G_γ`, and `0` otherwise.
- 3.6 (printed p. 141): `φ ∈ C_c^∞(G)` and `f ∈ C_c^∞(H)` have matching orbital integrals if
  `Δ(γ) Λ^G(φ, γ) = Λ^H(f, γ)` for every `γ ∈ H ∩ G'` (`G'` the regular semisimple set).
  By Remark 1 the equality does not depend on the Haar measure on the centralizer, provided
  the same measure is used on `H_γ = G_γ` in both orbital integrals.
- 7.5 (printed p. 166): for a cyclic extension `E/F` of number fields and any place `v` of
  `F`, with `E_v = E ⊗_F F_v`, `H_v = GL_m(E_v)` and `G_v = GL_{md}(F_v)`, the formula of 7.4
  defines a local transfer factor `Δ_v` on `H_v ∩ G'_v`, and `f_v`, `φ_v` have matching
  orbital integrals if `Λ^H(f_v, γ) = Δ_v(γ) Λ^G(φ_v, γ)` for every `γ ∈ H_v ∩ G'_v`, with
  the weighted orbital integral `∫ φ_v(g⁻¹ γ g) κ_v(g) dg`. At a place that splits in `E`,
  `E_v` is a product of copies of `F_v` and `κ_v` is trivial.

Derived content. `AreWeightedTransferMatching` is the definition of 7.5 with three changes,
made so that one definition serves all places of a number field and all applications: the
embedding `ι`, the character `ω` and the transfer factor `Δ` are parameters rather than the
specific `ι_b`, `κ_v ∘ det` and `Δ_v` of Henniart–Herb; the functions are arbitrary complex
functions rather than locally constant compactly supported ones; and the measures on the
centralizers are quantified, as in `KappaMatchAt`. For a field `E` and Henniart–Herb's data
it is their matching of 3.6, by `areWeightedTransferMatching_iff_areKappaMatching`.
`algebraRestrictionEmbedding` is the embedding of 3.1 for an algebra with a basis; at a place
`v` of a number field and the basis `1 ⊗ b_j` of `E_v` (the algebra `F_v ⊗_F E`) over `F_v`, it extends the
global embedding defined by `b`. The local transfer factor `Δ_v` of 7.5 is defined at every
place; at a finite place where `E_v` is a field, with the globally chosen `e₀`, it agrees with
the transfer factor of 3.3 at the rational elements (7.5).

## Relation to other results of the Library

- `Langlands.BaseChange.CyclicInductionTransfer` defines `restrictionMatrixAlgHom`,
  `restrictionEmbedding`, `inductionTransferFactor`, `KappaMatchAt` and `AreKappaMatching` for
  a field `E`; the two theorems above identify the present notions with them in that case.
- `Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement` uses
  `algebraRestrictionEmbedding` and `AreWeightedTransferMatching` at every place of a number
  field.
