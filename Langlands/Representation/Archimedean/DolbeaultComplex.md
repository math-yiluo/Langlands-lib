# The Dolbeault complex of a `(𝔤, K)`-module for a Hermitian grading

Lean module: `Langlands.Representation.Archimedean.DolbeaultComplex`. All declarations are in
namespace `Langlands.Archimedean`; those about the complex are in `HermitianGrading`.

## Mathematics

Let `G` be a Hermitian grading of a pair `(𝔤, K)` (module `HermitianGrading`), with
eigenspaces `𝔭⁺` and `𝔭⁻`. Let `V` be a `𝔤`-module (action `π`) with an action `ρ` of `K`, and
`E` a `𝔨`-module (action `σ`) with an action `σK` of `K`. The Dolbeault cochains of degree `q`
are the linear maps `Λ^q 𝔭⁻ ⊗ E → V` equivariant for `𝔨` and for `K`; a linear map
`Λ^q 𝔭⁻ ⊗ E → V` is the same as an alternating `q`-linear map `c : (𝔭⁻)^q → Hom(E, V)`, and
the cochains are the alternating maps with

* `X · c(Y₁, …, Y_q)(e) = Σ_j c(Y₁, …, [X, Y_j], …, Y_q)(e) + c(Y₁, …, Y_q)(X · e)` for
  `X ∈ 𝔨`;
* `c(Ad(k) Y₁, …, Ad(k) Y_q)(k · e) = k · c(Y₁, …, Y_q)(e)` for `k ∈ K`.

The differential is
`(d̄c)(Y₀, …, Y_q)(e) = Σ_j (−1)^j Y_j · c(Y₀, …, Ŷ_j, …, Y_q)(e)`.
Because `𝔭⁻` is abelian, this is the Chevalley–Eilenberg differential of `𝔭⁻` with
coefficients in `Hom(E, V)` (`Y` acting by `φ ↦ π(Y) ∘ φ`), without bracket terms. It is
defined on all alternating maps. It maps cochains to cochains when the actions on `V` are
compatible: the `𝔨`-condition is preserved because `π` is a Lie algebra map and
`[𝔨, 𝔭⁻] ⊆ 𝔭⁻`, and the `K`-condition is preserved when `ρ(k) π(Y) = π(Ad(k) Y) ρ(k)` for
`k ∈ K` and `Y ∈ 𝔭⁻` (implied by the last condition of `IsGKModule`, module
`HarishChandraPair`). Without such a condition the restriction can fail. Take
`𝔤 = sl₂(ℂ)`, `H₀ = diag(1/2, −1/2)`, `𝔭⁻ = ℂ E₂₁`, `K = {1, s}` of order two acting
trivially on `𝔤`, `V = ℂ²` with its standard `𝔤`-action and `ρ(s) = diag(1, −1)`, and `E = ℂ`
with `σ(H₀) = 1/2` and trivial `K`-action. Then `c(1) = e₁` is a cochain of degree `0`, but
`(d̄c)(E₂₁)(1) = e₂`, and the `K`-condition for `d̄c` at `s` fails.

For genuine pair modules, that is, a `(𝔤, K)`-module `V` and a `(𝔨, K)`-module `E` in the
sense of Knapp and Vogan, the cochains with `d̄` form the relative complex of the pair
`(𝔨 ⊕ 𝔭⁻, K)` with coefficients in `E` and `V`, `𝔭⁻` acting on `E` by zero. Knapp and Vogan,
*Cohomological Induction and Unitary Representations*, Princeton 1995 (file
`Knapp-Vogan--Cohomological induction and unitary representations (book)--1995.pdf`, SHA256
`c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`), Theorem 2.122, printed
p. 162, gives the Koszul resolution of the trivial module of a pair. For the pair
`(𝔨 ⊕ 𝔭⁻, K)`, with `𝔭⁻` as the `Ad(K)`-invariant complement of `𝔨`, tensoring this resolution
with `E` and inducing to `(𝔤, K)` gives the complex `R(𝔤, K) ⊗_K (Λ^q 𝔭⁻ ⊗ E)` of (2.128a),
printed p. 165, with differential (2.128b), printed p. 166. By Frobenius reciprocity, its
`Hom_{𝔤, K}` into `V` has terms `Hom_K(Λ^q 𝔭⁻ ⊗ E, V) = C^q(V; E)`. The dual differential is
`d̄`: the bracket terms of (2.128b) vanish because `[𝔭⁻, 𝔭⁻] = 0`, the terms acting on `E`
vanish because `𝔭⁻` acts on `E` by zero, and the one-based sign `(−1)^(i+1)` becomes the
zero-based sign `(−1)^j`. The explicit dual differential of a relative complex is (2.127b),
printed p. 165. The Lean definitions are used directly at the broader scope of independent
actions, and each statement assumes the compatibility it uses.

When `𝔤` is reductive and `𝔨 ⊕ 𝔭⁻` is a parabolic subalgebra with Levi factor `𝔨` and
abelian nilradical `𝔭⁻`, as for the complexified Lie algebra of a group of Hermitian type, the
cochains are also `C^q(V; E) = Hom_{𝔨, K}(E, Hom_ℂ(Λ^q 𝔭⁻, V))`. Here `Hom_ℂ(Λ^• 𝔲, V)` with
`𝔲 = 𝔭⁻` is the complex computing the `𝔲`-cohomology `H^*(𝔲, V)`, and `𝔨` acts on it by
`(X λ)(ξ) = X(λ(ξ)) − λ((ad X) ξ)`: Knapp and Vogan, §IV.10, (4.148), printed p. 312, while
(4.147) there describes the action of the centre of `U(𝔤)` on the values of the cochains. For
a general Hermitian grading, `𝔨 ⊕ 𝔭⁻` is a subalgebra in which `𝔭⁻` is an abelian ideal, but
`𝔭⁻` need not be the nilradical of `𝔨 ⊕ 𝔭⁻` (see `HermitianGrading.md`).

For a finite family of pairs `(aᵢ, bᵢ)` (the Casimir data of `WignerLemma`) the operator
`(hc)(Y₁, …, Y_q)(e) = Σᵢ pr₊(aᵢ) · c(pr₋(bᵢ), Y₁, …, Y_q)(e)` lowers the degree by one. For the
Casimir tensor of an invariant form, `Σᵢ pr₊(aᵢ) ⊗ pr₋(bᵢ) = Σ_a X_a ⊗ Y^a` for dual bases `X_a`
of `𝔭⁺` and `Y^a` of `𝔭⁻` (see `HermitianGrading.md`), and `h` is
`(hc)(ω ⊗ e) = Σ_a X_a · c(Y^a ∧ ω ⊗ e)`.

When `𝔭⁻` and every space of cochains are finite-dimensional, the index of the complex is
`I(V; E) = Σ_{q = 0}^{dim 𝔭⁻} (−1)^q dim C^q(V; E)`; cochains of degree `q > dim 𝔭⁻` vanish.

## Definitions

- `argumentDerivation D g`: for a linear endomorphism `D` of a module `N` and a function `g` of
  `q` arguments in `N`, `(D ⋆ g)(Y₁, …, Y_q) = Σ_j g(Y₁, …, D Y_j, …, Y_q)`. For alternating `g`,
  read as a linear map on `Λ^q N`, `D ⋆ g` is `g` composed with the action of `D` on `Λ^q N` by
  derivations. `argumentDerivation_apply` unfolds it.
- `dolbeaultCochains ρ π σK σ q`: the submodule of `𝔭⁻ [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)` of the
  cochains above; the `𝔨`-condition is written with `argumentDerivation (minusBracket X)`.
- `minusPostcomposition π`: `Y ↦ (φ ↦ π(Y) ∘ φ)` from `𝔭⁻` to `End(Hom(E, V))`
  (`minusPostcomposition_apply`).
- `dolbeaultDifferential π q`: `d̄` on all alternating maps, the Library's `wedgeOperator`
  (module `CochainWedgeContraction`) of `minusPostcomposition π`. `dolbeaultDifferential_apply`
  gives the formula above.
- `plusPostcomposition π a i`: `φ ↦ π(pr₊(aᵢ)) ∘ φ`.
- `dolbeaultHomotopy a b π q`: `h` on all alternating maps of degree `q + 1`, the Library's
  `contractionOperator` along the family `pr₋(bᵢ)` followed by `π(pr₊(aᵢ))`.
  `dolbeaultHomotopy_apply` gives `(hc)(Y)(e) = Σᵢ π(pr₊(aᵢ)) (c(pr₋(bᵢ), Y)(e))`.
- `dolbeaultCocycles ρ π σK σ q`: the cochains with `d̄c = 0`.
- `dolbeaultCoboundaries ρ π σK σ q`: the submodule of the cocycles of degree `q` formed by
  `0` in degree `0` and, in degree `q + 1`, by the cocycles `d̄c` with `c` a cochain of degree `q`.
  It is defined without assuming that `d̄` preserves the cochains or that `d̄ ∘ d̄ = 0`: it
  consists of those cocycles that are of the form `d̄c`.
- `dolbeaultCocyclesAddCommGroup`: the additive group structure of the cocycles as a
  submodule, declared as an instance so that the quotient below is found.
- `dolbeaultCohomology ρ π σK σ q`: cocycles modulo coboundaries.
- `dolbeaultIndex ρ π σK σ`: `Σ_{q = 0}^{dim 𝔭⁻} (−1)^q dim C^q(V; E)` with
  `dim = Module.finrank`. It is the index of the complex when `𝔭⁻` and every `C^q(V; E)` are
  finite-dimensional; `Module.finrank` is `0` on infinite-dimensional spaces, so the statements
  that use it assume finite dimensionality.

No compatibility between `ρ` and `π`, or between `σK` and `σ`, is built into the definitions;
statements about the complex are to assume what they use, for instance
`ρ(k) π(X) = π(Ad(k) X) ρ(k)`, the last condition of `IsGKModule` (module `HarishChandraPair`).
No finiteness of `E` is assumed.
