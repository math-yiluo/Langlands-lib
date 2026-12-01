# The archimedean data of the Harris similitude group

The module `Langlands.Shimura.Unitary.SimilitudeArchimedean` defines, for Kottwitz's group of
unitary similitudes attached to a central simple algebra with involution of the second kind,
the real Lie algebra `𝔤`, its complexification `𝔤_ℂ`, the group `K_∞` (the centralizer of
Kottwitz's homomorphism `h₀`), its Lie algebra `𝔨` and complexification `𝔨_ℂ`, and the
exponential map `𝔤 → GG(ℝ)`. These are the archimedean data of Matsushima's formula as
Kottwitz states it (Kottwitz 1992, printed p. 655: `𝔤 = Lie(G(ℝ))` and `H^i(𝔤, K_∞; π_∞ ⊗ ξ)`).

## Setting

The variables are those of `CentralSimpleUnitaryData` (module
`Langlands.Shimura.Unitary.CMData`): a totally real field `E`, a totally imaginary quadratic
extension `K` of `E`, and `D : CentralSimpleUnitaryData E K A n`, a central simple `K`-algebra
`A` of degree `n` with an involution of the second kind, together with a `ℚ`-algebra structure on
`A` compatible with `E`. `σ = D.rationalInvolution` is the involution as a `ℚ`-linear map, and
the group

```text
GG(R) = {x ∈ A ⊗_ℚ R : x x* ∈ R^×}
```

is Kottwitz's group `G` (Kottwitz 1992, §1, printed p. 654); its real points are the Library's
`σ.Points ℝ = (σ.baseChange ℝ).similitudes`, pairs `(x, c)` with `x x* = c`. The charts
`C : HarrisSignatureCharts D.toSecondKindInvolution n Φ` (module
`Langlands.Shimura.Unitary.HarrisLevels`) identify `ℝ ⊗_E A` at each real place `τ` of `E` with
`Mₙ(ℂ)`, carrying the involution to the adjoint of a Hermitian form of signature `(n - 1, 1)` at
the distinguished place `C.distinguished` and `(n, 0)` at the others. The Library assembles them
into the real matrix model `D.realMatrixEquiv C : ℝ ⊗_ℚ A ≃ₐ[ℝ] ∏_{τ : E → ℝ} Mₙ(ℂ)`
(module `Langlands.Shimura.Unitary.RealSplitting`).

## The Lie algebra

- `D.realLieAlgebra` is `(σ.baseChange ℝ).similitudeLieAlgebra`,

  ```text
  𝔤 = {X ∈ ℝ ⊗_ℚ A : X + X* ∈ ℝ · 1},
  ```

  a real Lie subalgebra of `ℝ ⊗_ℚ A` under the commutator (module
  `Langlands.Shimura.Unitary.SimilitudeLieAlgebra`). This is the Lie algebra of `GG(ℝ)`: the
  tangent space at `(1, 1)` of the equation `x x* = c` consists of the pairs `(X, c)` with
  `X + X* = c · 1`, and since `ℝ → ℝ ⊗_ℚ A` is injective (`A ≠ 0`) the scalar `c` is
  determined by `X`, so the projection `(X, c) ↦ X` identifies that tangent space with `𝔤`;
  `pointsExp` below maps `𝔤` into `GG(ℝ)`.
- `D.realAdjoint : σ.Points ℝ →* Module.End ℝ 𝔤` is the adjoint action `Ad(g) X = g X g⁻¹`;
  it acts by Lie algebra automorphisms (`AlgebraInvolution.similitudeAdjoint_lie`).
- `D.complexLieAlgebra` is `𝔤_ℂ = ℂ ⊗_ℝ 𝔤` with Mathlib's complex Lie algebra structure on a
  scalar extension (`LieAlgebra.ExtendScalars`).

## Kottwitz's `h₀` and `K_∞`

Kottwitz (1992, printed p. 654) fixes an `ℝ`-algebra homomorphism `h₀ : ℂ → D ⊗ ℝ` with
`h₀(z)* = h₀(z̄)` such that `x ↦ h₀(i)⁻¹ x* h₀(i)` is a positive involution; `h` is the inverse
of the restriction of `h₀` to `ℂ^×`, `X_∞` is the `G(ℝ)`-conjugacy class of `h`, and
`X_∞ = G(ℝ)/K_∞`, where `K_∞` is the centralizer of `h` in `G(ℝ)`.

- `D.kottwitzRealHom C : ℂ →ₐ[ℝ] ℝ ⊗_ℚ A` is the underlying algebra homomorphism of the
  Library's `D.realPositiveKottwitzHom C` (module `Langlands.Shimura.Unitary.RealPositivity`),
  an `AlgebraInvolution.PositiveComplexHom` of `σ.baseChange ℝ`: it satisfies
  `h₀(z)* = h₀(z̄)` (the field `star_compatible` of `AlgebraInvolution.ComplexHom`) and its
  twisted involution `x ↦ h₀(i)⁻¹ x* h₀(i)` is positive (the certificate carried by
  `PositiveComplexHom`, proved in `RealPositivity` from the matrix model). It is therefore a
  homomorphism `h₀` of the kind Kottwitz fixes, built from the charts `C`; no other choice is
  made here.
- `D.kottwitzConjugationHom C : ConjugationHom ℂˣ (σ.Points ℝ)` is the restriction of `h₀` to
  `ℂ^×`, as a point of the Library's conjugation action of `GG(ℝ)` on homomorphisms
  `ℂ^× → GG(ℝ)` (module `Langlands.Shimura.Unitary.Domain`).
- `D.archimedeanCentralizer C : Subgroup (σ.Points ℝ)` is `K_∞`, the stabilizer of
  `D.kottwitzConjugationHom C` under conjugation. `archimedeanCentralizer_eq_centralizer`
  identifies it with the centralizer of the image of `h₀|ℂ^×` (the Library's
  `ConjugationHom.stabilizer_eq_centralizer`); since `h` is the inverse of `h₀|ℂ^×`, it has the
  same image, so this is Kottwitz's `K_∞`. `mem_archimedeanCentralizer_iff`: `g ∈ K_∞` if and
  only if `g h₀(z) = h₀(z) g` in `ℝ ⊗_ℚ A` for every `z ∈ ℂ`. The Library's
  `ConjugationHom.Domain` of `D.kottwitzConjugationHom C` is `GG(ℝ) ⧸ K_∞`, and
  `ConjugationHom.domainEquivOrbit` identifies it with the conjugacy class of `h₀|ℂ^×`, not
  with that of `h` (the two classes are different sets of homomorphisms: conjugation preserves
  the multiplier, and at `z = 2` the multiplier of `h₀(z)` is `4` while that of `h(z)` is
  `1/4`). Pointwise inversion `φ ↦ (z ↦ φ(z)⁻¹)` commutes with conjugation and carries the
  class of `h₀|ℂ^×` bijectively onto the class of `h`, so `GG(ℝ) ⧸ K_∞` is identified
  `GG(ℝ)`-equivariantly with Kottwitz's `X_∞`; the module does not formalize this inversion.
- `D.archimedeanCentralizerLie C : LieSubalgebra ℝ 𝔤` is `𝔨 = {X ∈ 𝔤 : X h₀(z) = h₀(z) X for
  all z ∈ ℂ}`, the Lie algebra of `K_∞` (the Lie algebra of the centralizer of a set of
  elements is the centralizer of that set in the Lie algebra). `pointsExp_mem_archimedeanCentralizer`
  proves `exp(𝔨) ⊆ K_∞`.
- `D.complexArchimedeanCentralizerLie C : LieSubalgebra ℂ 𝔤_ℂ` is `𝔨_ℂ`, the complex Lie
  subalgebra of `𝔤_ℂ` generated by `1 ⊗ 𝔨` (equal to the complex span of `1 ⊗ 𝔨`, which is
  closed under the bracket).

## The exponential map

- `D.realMatrixEquiv_involution`: the matrix model carries `σ.baseChange ℝ` to the Library's
  `harrisArchimedeanInvolution` (the `D`-form of `HarrisSignatureCharts.realMatrixEquiv_involution`).
- `D.realExp C X = e⁻¹(exp(e X))` with `e = D.realMatrixEquiv C` and Mathlib's
  `NormedSpace.exp` on `∏_τ Mₙ(ℂ)`. The exponential series does not depend on the norm; the
  proofs use the operator norm on matrices (`Matrix.Norms.Operator`) only to apply Mathlib's
  lemmas. Proved: `realExp_zero`, `realExp_add_of_commute` (`exp(X + Y) = exp X exp Y` for
  commuting `X, Y`), `realExp_neg_mul` and `realExp_mul_neg`, `realExp_algebraMap`
  (`exp(c · 1) = e^c · 1`), `realExp_involution` (`exp(X)* = exp(X*)`, from
  `AlgebraInvolution.apply_exp`: a real involution of a finite-dimensional real Banach algebra
  commutes with the exponential series, being a continuous ring homomorphism to the opposite
  algebra), `commute_realExp`, `realExp_units_conj` (`exp(u X u⁻¹) = u exp(X) u⁻¹`), and
  `hasDerivAt_realExp_smul`: for every real linear functional `ℓ` on `ℝ ⊗_ℚ A`, the function
  `t ↦ ℓ(exp(tX))` has derivative `ℓ(X)` at `0`.
- For `X ∈ 𝔤` with `X + X* = c · 1`, `X* = c - X` commutes with `X`
  (`commute_involution_of_mem_realLieAlgebra`), hence
  `exp(X) exp(X)* = exp(X + X*) = e^c · 1` (`realExp_mul_involution`).
  `D.pointsExp C X : σ.Points ℝ` is the similitude `(exp X, e^c)`, with inverse unit
  `exp(-X)`; `c` is the scalar chosen by `AlgebraInvolution.lieScalar`.
- `realExp_realAdjoint`: `exp(Ad(g) X) = g exp(X) g⁻¹` for `g ∈ GG(ℝ)`.

## Provenance

The group `G`, the homomorphism `h₀` with its positivity condition, `X_∞` and `K_∞` are
Kottwitz's (Kottwitz 1992, §1, printed p. 654); `𝔤 = Lie(G(ℝ))` and the pair `(𝔤, K_∞)` are
those of Matsushima's formula on printed p. 655. The homomorphism used is the Library's
`D.realPositiveKottwitzHom C`, whose compatibility and positivity are proved in the Library.
The Lie algebras, the complexifications and the exponential map are the standard ones for a
linear algebraic group; the module proves every property it states and asserts no further
result from the literature.
