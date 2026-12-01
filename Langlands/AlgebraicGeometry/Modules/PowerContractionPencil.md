# Pencils of contractions on first cohomology

Let `f : X ⟶ Spec K` be a scheme over a field `K`, let `P` be a module sheaf on `X` with a
frame around every point (for example the inverse `L⁻¹` of a line bundle `L`), write `Pⁿ` for
`tensorPow P n` and `Vₙ` for the `K`-vector space `(relativeCohomology f 1).obj Pⁿ`, i.e.
`H¹(X, Pⁿ)`. A morphism `g : Pᵃ ⟶ 𝒪_X` (with `P = L⁻¹`, a global section of `Lᵃ`) induces
contractions `contractTo g n m h : Pⁿ ⟶ Pᵐ` for `h : n = a + m` (module `PowerContraction`),
and hence `K`-linear maps `Vₙ → Vₘ`.

This file combines the Koszul injectivity of the module `PowerContractionKoszul` with the
linear-algebra lemma `ShiftedPencil.eventually_subsingleton` (module
`Langlands.LinearAlgebra.ShiftedPencilVanishing`). These are steps of the Library's proof of
Enriques–Severi–Zariski vanishing (`H¹(X, L⁻ᵐ) = 0` for `m ≫ 0`; Stacks Project,
Lemma 33.48.2, tag 0FD8). The Stacks proof also multiplies `H¹` by sections, but after
embedding `X` in projective space: it stabilizes the dimensions of `H¹` and finds one section
whose multiplication map is both zero and injective on the stabilized spaces. The argument
here, with two relatively prime sections and a pencil of contractions on `X` itself, is
internal to the Library.

## Definitions

- `CoeffRelPrime g g'` for `g : Pᵃ ⟶ 𝒪_X`, `g' : Pᵇ ⟶ 𝒪_X`: for every frame `e` of `P` on
  an open `W` and every `x ∈ W`, the germs at `x` of `coeff g e = g(eᵃ)` and
  `coeff g' e = g'(eᵇ)` are relatively prime (`IsRelPrime`). This is the hypothesis `hrel` of
  `relativeCohomology_one_eq_zero_of_contract`.
- `contractH1 f g n m h : Vₙ →ₗ[K] Vₘ` is the underlying linear map of
  `(relativeCohomology f 1).map (contractTo g n m h)`.

## Lemmas

- `contractH1_comm` (assuming frames around every point, `hP`): contractions by two maps
  commute on `H¹`, from `contractTo_comm` and functoriality.
- `contractH1_sub_smul` (assuming `hP`): for `c ∈ K`,
  `contractH1 (g − c • g') = contractH1 g − c • contractH1 g'`, where `c • g'` is
  `scalarHom (scalarsFromBase f c) g'`. It follows from `contractTo_sub_smul`, the additivity
  of `H¹` on morphisms (via the linear map `relativeCohomologyHomLinearMap`) and
  `relativeCohomology_map_scalarHom`.
- `eq_zero_of_contractH1` (assuming `hP`, factorial stalks `hUFD`, and
  `hH0 : Γ(X, Pᵏ) = 0` for all `k > 0`): for `k > 0`, a class of `H¹(X, Pⁿ)` killed by the
  contractions by `G` and `h` with `CoeffRelPrime G h` is zero. This restates
  `relativeCohomology_one_eq_zero_of_contract`.

## Injectivity of a contraction in high degrees

`eventually_injective_contractH1` (assuming `hP`, `hUFD`, `hH0`, `K` algebraically closed and
every `Vₖ` finite-dimensional): let `h : Pᵇ ⟶ 𝒪_X` and `g₀, g₁ : Pᵃ ⟶ 𝒪_X` with `a > 0`,
such that `CoeffRelPrime g₀ h` and `CoeffRelPrime (g₁ − c • g₀) h` for every `c ∈ K`. Then
the contraction by `h`, `V_{k+b} → Vₖ`, is injective for all large `k`.

Proof. Let `Uₖ ⊆ V_{k+b}` be the kernel of the contraction by `h`. For `G = g₀, g₁` the
contraction by `G`, `V_{k+a+b} → V_{k+b}`, commutes with the contraction by `h`
(`contractH1_comm`), so it maps `U_{k+a}` into `Uₖ`; call the restrictions `A k` (for `g₀`)
and `B k` (for `g₁`). They commute (`contractH1_comm` for `g₀` and `g₁`). For `k ≥ 1`, a
vector `x ∈ U_{k+a}` with `G x = 0` is killed by both `G` and `h`, so it is zero by
`eq_zero_of_contractH1`; applied to `G = g₀` this makes `A k` injective, and applied to
`G = g₁ − c • g₀` together with `contractH1_sub_smul` it makes `B k − c • A k` injective.
`ShiftedPencil.eventually_subsingleton` (with shift `a > 0`) then shows that `Uₖ = 0` for
large `k`, i.e. the contraction by `h` is injective.

## Vanishing of `H¹` in high degrees

`eventually_subsingleton_H1` (assuming `hP`, `K` algebraically closed and every `Vₖ`
finite-dimensional): let `h₀, h₁ : Pᵇ ⟶ 𝒪_X` with `b > 0` such that the contraction by `h₀`
and, for every `c ∈ K`, the contraction by `h₁ − c • h₀` are injective `V_{k+b} → Vₖ` for large
`k`. Then `Vₖ = H¹(X, Pᵏ)` is zero for all large `k`.

Proof. Apply `ShiftedPencil.eventually_subsingleton` with shift `b` to the spaces `Vₖ` and the
commuting families `A k = contractH1 h₀`, `B k = contractH1 h₁` (`contractH1_comm`); the
injectivity of `B k − c • A k` is the hypothesis on `h₁ − c • h₀`, rewritten by
`contractH1_sub_smul`.
