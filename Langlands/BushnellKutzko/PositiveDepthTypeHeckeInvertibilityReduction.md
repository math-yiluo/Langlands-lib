# Invertibility of the Hecke kernels of a simple type of kind (a), from the dimension and factorization properties of its intertwining

The module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeInvertibilityReduction` proves the
theorem

`positiveDepthTypeHeckeInvertibilityReduction : PositiveDepthTypeHeckeInvertibilityReductionStatement.{uF, uρ}`.

That statement (module of the same name) is the implication

`PositiveDepthTypeIntertwiningDimensionStatement → PositiveDepthTypeHeckeFactorizationStatement → PositiveDepthTypeHeckeInvertibilityStatement`.

So the theorem derives invertibility of the Hecke kernels `cosetKernel ρ x Θ` of a simple type
`(J, ρ)` of kind (a) at `x ∈ B_β^×` from two properties of its intertwining. The first is the
bound `dim I_y(ρ) ≤ 1` for `y ∈ B_β^×`. The second is a factorization of the intertwining
double cosets `J y J` along involutions. Invertibility is meant for the coset convolution
`conv J` of `Langlands.Representation.Hecke.CosetKernel`, among coset-finite Hecke kernels
(`IsConvUnit` of `Langlands.Representation.Hecke.CosetKernelUnits`).

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), `bushnell-kutzko-1993-admissible-dual-gln` (SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`; PDF page = printed page
+ 12): the proof of Main Theorem (5.6.6) in (5.6.7)–(5.6.15), printed pp. 190–193; the
Hecke algebra formalism of §4.1, printed pp. 143–144; and the unitary structures of §4.3,
printed pp. 152–154, in particular the involution `Φ̄(g) = Φ(g⁻¹)‾` and the positive definite
form (4.3.2). The section "Relation to the source" below compares the two arguments.

The generic lemmas lie in the namespace `Langlands.BushnellKutzko.HeckeInvertibility`. In the
first two groups `G` is a group, `J` a subgroup, and `ρ` a representation of `J` on a complex
vector space `W`. Kernels are maps `G → End_ℂ(W)`, as in `CosetKernel`. `e = unit ρ` is the
unit kernel. `cosetKernel ρ x T` is supported on `J x⁻¹ J` and has value `T` at `x⁻¹`.

## Kernels supported on double cosets

- `OneDim ρ x`: every `T'` with `IsIntertwinerAt ρ x T'` is a scalar multiple of every
  nonzero `T` with `IsIntertwinerAt ρ x T`. In other words, the space of such maps has
  dimension at most one.
- `IntertwinesAt ρ x`: some nonzero `T` satisfies `IsIntertwinerAt ρ x T`.
- `isIntertwinerAt_apply_inv`: for a Hecke kernel `f`, the value `f(x⁻¹)` satisfies
  `IsIntertwinerAt ρ x`.
- `apply_of_mem`: for a Hecke kernel `f` and `g ∈ J`, `f(g) = f(1) ∘ ρ(g)`.
- `exists_of_cosetKernel_ne_zero`: a point where `cosetKernel ρ x T` is nonzero has the form
  `a x⁻¹ b` with `a, b ∈ J`.
- `cosetKernel_zero`: `cosetKernel ρ x 0 = 0`.
- `mem_of_mul_mem`: if `a g b ∈ J` with `a, b ∈ J`, then `g ∈ J`.
- `mem_doubleCoset_iff`, `mem_doubleCoset_mul_iff`: membership in the pointwise products
  `J {x} J` and `J {x} J {s} J` is the existence of `a, b (, c) ∈ J` with `g = a x b` (resp.
  `g = a x b s c`).
- `conv_cosetKernel_support`: a point where
  `conv J (cosetKernel ρ x T) (cosetKernel ρ y S)` is nonzero has the form `a x⁻¹ b y⁻¹ c`
  with `a, b, c ∈ J`.
- `conv_zero_left`: `conv J 0 p = 0`.
- `id_ne_zero`, `unit_ne_zero`, `isConvUnit_ne_zero`: for `W ≠ 0`, the identity, the unit
  kernel and every invertible kernel are nonzero.
- `isConvUnit_of_left_right`: a coset-finite Hecke kernel with a right inverse `p` and a left
  inverse `q`, both coset-finite Hecke kernels, is invertible. Associativity gives `p = q`.
- `isConvUnit_of_smul_unit`: if `f * p = α • e` and `p * f = β • e` with `α, β ≠ 0`, then `f`
  is invertible, with right inverse `α⁻¹ • p` and left inverse `β⁻¹ • p`.
- `isIntertwinerAt_one_id`: the identity satisfies `IsIntertwinerAt ρ 1`.
- `eq_smul_unit`: let `W ≠ 0` and `OneDim ρ 1`. A Hecke kernel `f` that vanishes off `J`
  equals `c • e`, with `f(1) = c • id`. This is Schur's lemma in the form used here: `f(1)` is
  a self-intertwiner of `ρ`, so `f(1) = c • id`, and `apply_of_mem` gives the value on `J`.

## Kernels for a unitary `ρ`

In this group `W` is a finite-dimensional complex inner product space.

- `adjointKernel f` is the kernel `g ↦ f(g⁻¹)^*`, where `^*` is `LinearMap.adjoint`. For an
  invariant inner product this is the involution `Φ ↦ Φ̄` of BK93 §4.3, written there for
  functions with values in the endomorphisms of a space with an invariant positive definite
  form.
- `adjoint_rho`: if `ρ` preserves the inner product, then `ρ(j)^* = ρ(j⁻¹)`.
- `isHeckeKernel_adjointKernel`: for such `ρ`, `f^*` is a Hecke kernel when `f` is one.
- `adjointKernel_adjointKernel`, `isCosetFinite_adjointKernel`, `adjointKernel_ne_zero`:
  `f^{**} = f`, `f^*` is coset-finite when `f` is, and `f^* ≠ 0` when `f ≠ 0`.
- `conv_adjointKernel_one_ne_zero` (**positivity**): for a nonzero coset-finite Hecke kernel
  `f`, `(f * f^*)(1) ≠ 0`. The proof chooses `g` with `f(g) ≠ 0`; the representative `y₀` of
  the coset `gJ` also has `f(y₀) ≠ 0`. It then chooses `v` with `f(y₀)^* v ≠ 0`.
  `(f * f^*)(1)` is the sum over the cosets `yJ` of `f(y) ∘ f(y)^*`. So the real part of
  `⟪v, (f * f^*)(1) v⟫` is `∑_{yJ} ‖f(y)^* v‖²`, a finite sum of nonnegative terms with a
  positive term at `y₀`. The lemma does not use invariance of the inner product. BK93 (4.3.2)
  states the corresponding fact through traces: `tr_W((Φ * Φ̄)(1)) > 0` for `Φ ≠ 0`.
- `conv_adjointKernel_left_one_ne_zero`: `(f^* * f)(1) ≠ 0`. This is positivity for `f^*`,
  since `f^{**} = f`.

The next three theorems assume that `W ≠ 0`, that `ρ` preserves the inner product, that
`OneDim ρ 1` holds, and that every orbit `J · yJ` in `G/J` is finite.

- `isConvUnit_of_normalizes`: let `x` normalize `J` (`x g x⁻¹ ∈ J ↔ g ∈ J`), and let `T ≠ 0`
  satisfy `IsIntertwinerAt ρ x T`. Then `f = cosetKernel ρ x T` is invertible.
  Proof: `f^*` is supported on `J x J`. So `f * f^*` and `f^* * f` are supported on
  `J x⁻¹ J x J = J` and on `J x J x⁻¹ J = J`. By `eq_smul_unit`, `f * f^* = α • e` and
  `f^* * f = β • e`. Positivity gives `α ≠ 0` and `β ≠ 0`, and `isConvUnit_of_smul_unit`
  concludes.
- `isConvUnit_of_involution`: let `s * s = 1` and `OneDim ρ s`. Suppose that every element
  of `J s J s J` at which some nonzero map intertwines lies in `J` or in `J s J`. Then
  `f = cosetKernel ρ s T` is invertible for every nonzero `T` with `IsIntertwinerAt ρ s T`.
  Proof: if `s ∈ J`, then `s` normalizes `J` and the previous theorem applies. Otherwise
  `J s J` does not meet `J`, so `f(1) = 0`. Write `h = f * f`.
  - On `J`: `h(g) = h(1) ∘ ρ(g)`, and `h(1) = α • id` by `OneDim ρ 1`.
  - On `J s J = J s⁻¹ J`: `h(s) = β • T` by `OneDim ρ s`, so `h` agrees with `β • f` there.
  - Elsewhere `h` vanishes. Suppose `h(g) ≠ 0`. Then `g⁻¹ ∈ J s J s J`
    (`conv_cosetKernel_support`), and the nonzero map `h(g)` intertwines at `g⁻¹`
    (`IsHeckeKernel.isIntertwinerAt`). So `g⁻¹ ∈ J ∪ J s J` by hypothesis, a contradiction.

  This gives the quadratic relation `f * f = α • e + β • f`. Next, `f^*` is a Hecke kernel
  supported on `J s⁻¹ J`. By `eq_cosetKernel` and `OneDim ρ s`, `f^* = γ • f` for some `γ`.
  Hence `(f * f^*)(1) = γ • (α • id + β • f(1)) = γα • id`. Positivity forces `α ≠ 0`, and
  `isConvUnit_of_quadratic` concludes.
- `isConvUnit_of_factorization`: the setting is this.
  - `p` normalizes `J`, and `IntertwinesAt ρ p` holds.
  - `l = [s₁, …, s_k]` is a list of involutions with `OneDim ρ sᵢ`, `IntertwinesAt ρ sᵢ`
    and the support property of `isConvUnit_of_involution`.
  - Write `x_j = p s₁ ⋯ s_j`. For `j < k`, every element of `J x_j J s_{j+1} J` at which
    some nonzero map intertwines lies in `J x_{j+1} J`.
  - `OneDim ρ x_k` holds.

  Then `cosetKernel ρ x Θ` is invertible for every `x ∈ J x_k J` and every nonzero `Θ` with
  `IsIntertwinerAt ρ x Θ`.
  Proof: induction on `j ≤ k` gives a nonzero `T_j` with `IsIntertwinerAt ρ x_j T_j` and
  `cosetKernel ρ x_j T_j` invertible.
  - For `j = 0`, use `isConvUnit_of_normalizes` at `p`.
  - For the step, let `T_s ≠ 0` intertwine at `s_{j+1}`. The kernel
    `F = cosetKernel ρ s_{j+1} T_s * cosetKernel ρ x_j T_j` is invertible, by
    `isConvUnit_of_involution` and `IsConvUnit.conv`. A point `g` with `F(g) ≠ 0` has
    `g⁻¹ ∈ J x_j J s_{j+1} J`, and `F(g)` is a nonzero map intertwining at `g⁻¹`. So
    `g⁻¹ ∈ J x_{j+1} J`, and `F` is supported on `J x_{j+1}⁻¹ J`. By `eq_cosetKernel`,
    `F = cosetKernel ρ x_{j+1} T_{j+1}` with `T_{j+1} = F(x_{j+1}⁻¹)`. Here `T_{j+1} ≠ 0`
    because `F` is invertible, hence nonzero.

  Finally write `x = a x_k b` with `a, b ∈ J`. `cosetKernel ρ x Θ` vanishes off
  `J x_k⁻¹ J`. By `eq_cosetKernel` and `OneDim ρ x_k`, it equals
  `c • cosetKernel ρ x_k T_k`. Here `c ≠ 0` because `Θ ≠ 0`, and `IsConvUnit.smul`
  concludes.

## Invariant positive forms

In this group `K` is a group and `V` a complex vector space.

- `basisCore`: a positive definite Hermitian form (`InnerProductSpace.Core`) on `V`. It is
  the `ℓ²` inner product of the coordinates in the basis `Module.Free.chooseBasis ℂ V`.
- `averagedForm σ hσ c`: for a representation `σ` of `K` on `V` with finite image and a
  positive definite Hermitian form `c`, the form `⟪x, y⟫ = ∑_{A ∈ σ(K)} c(A x, A y)`. It is a
  `σ`-invariant positive definite form (`InvariantPositiveForm σ`). Invariance holds because
  `A ↦ A σ(g)` permutes the finite image `σ(K)`. Definiteness uses the term `A = 1`.
- `finite_range_of_openNormal`: a representation of a compact topological group `K` that is
  trivial on an open normal subgroup `N` has finite image. It factors through the finite
  group `K/N`.

## Intertwining spaces

- `toIntertwiningSpace`: a map `T` with `IsIntertwinerAt ρ x T` as an element of
  `intertwiningSpace ρ ρ x` of `Langlands.BushnellKutzko.RepresentationIntertwining`.
- `intertwines_of_intertwinesAt`, `intertwinesAt_of_intertwines`: `IntertwinesAt ρ x` is
  equivalent to `Intertwines ρ ρ x`.
- `oneDim_of_finrank_le_one`: for finite-dimensional `W`,
  `finrank ℂ (intertwiningSpace ρ ρ x) ≤ 1` gives `OneDim ρ x`.
- `isConvUnit_of_factorization_of_form`: `isConvUnit_of_factorization` for finite-dimensional
  `W ≠ 0`, with the inner product taken from an invariant positive form
  `b : InvariantPositiveForm ρ`. The form is installed as the inner product structure of `W`
  by `InnerProductSpace.Core.toNormedAddCommGroup` and `InnerProductSpace.ofCore`.

## `positiveDepthTypeHeckeInvertibilityReduction`

Proof. Assume the two premises. Take data of kind (a) for `(J, ρ)`, an element `x` with
image in `B_β^×`, and a nonzero `Θ ∈ intertwiningSpace ρ ρ x`.

1. `J` is compact and open (`GLSimpleTypeData.isCompact_isOpen`, applied to
   `GLSimpleTypeData.positiveDepth`). So every orbit `J · yJ` in `G/J` is finite
   (`finite_orbit_mk_of_isCompact_isOpen`).
2. `ρ` is finite-dimensional. The data of kind (a) contain an isomorphism of `ρ` with
   `κ ⊗ σ`, whose carrier is `(Fin dκ → ℂ) ⊗ (Fin dσ → ℂ)`.
3. The image of `ρ` is finite. The representation is smooth and finite-dimensional, so it is
   trivial on an open normal subgroup of the compact group `J`
   (`Renard.CompactRepresentation.exists_openNormal_trivial_of_finiteDimensional`). Then
   `finite_range_of_openNormal` applies, and `averagedForm` of `basisCore` is a
   `J`-invariant positive definite form on the carrier of `ρ`.
4. The carrier of `ρ` is nonzero, since otherwise `Θ = 0`.
5. By the dimension premise and `oneDim_of_finrank_le_one`, `OneDim ρ y` holds for every
   `y` with image in `B_β^×`. In particular it holds for `y = 1`.
6. `x` intertwines `ρ`, since `Θ ≠ 0`. The factorization premise at `x` gives `p` and
   `l = [s₁, …, s_k]`. The proof translates its clauses into the hypotheses of
   `isConvUnit_of_factorization`:
   - `J.map (MulAut.conj p) = J` becomes `p g p⁻¹ ∈ J ↔ g ∈ J`;
   - membership in the pointwise double cosets becomes the existential form of
     `mem_doubleCoset_iff` and `mem_doubleCoset_mul_iff`;
   - membership in `representationSelfIntertwining` becomes `IntertwinesAt`.

   `OneDim` at `p s₁ ⋯ s_k` comes from step 5, since `toLin (p s₁ ⋯ s_k)` is a product of
   elements of the subgroup `centralizerUnitGroup S.b`.
7. `isConvUnit_of_factorization_of_form` then shows that `cosetKernel ρ x Θ` is invertible.
   That is the conclusion of `PositiveDepthTypeHeckeInvertibilityStatement`.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Relation to the source

The kernels of this module take values in `End_ℂ(W)` for the space `W` of `ρ`. They form the
algebra BK93 calls `H(G, ρ̌)` (printed p. 143), as explained in
`Langlands.Representation.Hecke.CosetKernel` and in the page of
`PositiveDepthTypeHeckeInvertibilityStatement`. The anti-isomorphism `H(G, ρ̌) → H(G, ρ)` of
printed p. 143 preserves the unit, reverses products and replaces a support `J x⁻¹ J` by
`J x J`, so it carries invertibility of functions supported on one double coset from one
algebra to the other.

BK93 obtains the invertibility of the functions supported on one double coset from the
support-preserving isomorphism `Ψ` of (5.6.6) between an affine Hecke algebra and
`H(G, λ)`. Its proof in (5.6.7)–(5.6.15) runs as follows:

- a nonzero intertwiner at `Π(𝔅)` is an automorphism (5.6.7). Its inverse gives an inverse of
  the function supported on `J Π(𝔅) J`, which is computed directly, using that `Π(𝔅)`
  normalizes `J` (5.6.8);
- write `n = e(𝔅|𝔬_E)` for the integer BK93 calls `e` in (5.6.6) (on this page `e` is the
  unit kernel). For the generators `sᵢ`, `0 ≤ i ≤ n − 1`, the intertwining at `sᵢ` has
  dimension one (5.6.10). For `1 ≤ i ≤ n − 1` this comes from the map `Ψ₀` of (5.6.5),
  printed p. 189, which is defined on the finite subalgebra `H₀(n, q_E^f)` and preserves
  supports. The element `s₀` is defined on printed p. 191 as a conjugate by `Π(𝔅)`, and its
  case follows on conjugating by a function supported on `J Π(𝔅) J` as in (5.6.8). The
  functions supported on `J sᵢ J` are then invertible because `[sᵢ]` is invertible in
  `H(n, q_E^f)` by the quadratic relation (5.4.6)(ii);
- a product along a reduced word is supported on one double coset ((5.6.11)–(5.6.13), with
  (1.6.1));
- the intertwining at the elements of `W̃(𝔅)` has dimension at most one (5.6.15).

The proof here follows this order: the normalizing element first, then the involutions, then
induction along the word. It uses the group-theoretic facts of the source only through the
two premises. It differs from the source in two places.

- **The involutions.** The quadratic relation is not transported from the affine Hecke
  algebra. Only its shape `f * f = α • e + β • f` is derived, from the support clause for
  `J s J s J` and the dimension bounds at `1` and `s`. The constant `α` is shown nonzero by
  the positivity of BK93 §4.3: `ρ` carries an invariant inner product, and `(f * f^*)(1)` is
  nonzero for every nonzero kernel `f`.
- **The normalizing element.** The inverse is not built from the inverse of the intertwiner.
  The adjoint kernel `f^*` is an inverse up to a nonzero scalar, by the dimension bound at
  `1` and positivity.

Irreducibility of `ρ` is not used. Schur's lemma enters only through the dimension bound at
`y = 1`. As BK93 (4.3.3)(i) remarks, the involution and the positive form of §4.3 exist
without irreducibility once an invariant inner product is chosen. Here that inner product is
`averagedForm`.
