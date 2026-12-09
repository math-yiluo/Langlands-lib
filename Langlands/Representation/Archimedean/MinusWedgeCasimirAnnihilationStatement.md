# `Ω_𝔨 + Z` acts by zero on `Λ^q 𝔭⁻`

Lean module: `Langlands.Representation.Archimedean.MinusWedgeCasimirAnnihilationStatement`. It
states one proposition, `MinusWedgeCasimirAnnihilationStatement` (a `Prop`-valued definition,
namespace `Langlands.Archimedean`), and proves nothing. The objects are those of the modules
`HermitianGrading` and `DolbeaultComplex`.

## Setting and conventions

`(𝔤, K)` is a `HarishChandraPair` and `G` a Hermitian grading of it, with grading element `H₀`,
eigenspaces `𝔭⁺` (eigenvalue `1`) and `𝔭⁻` (eigenvalue `−1`) of `ad H₀`, and projections
`pr₊`, `pr₀`, `pr₋` onto `𝔭⁺`, `𝔨`, `𝔭⁻`.

*Casimir data.* A finite family of pairs `(aᵢ, bᵢ)` of elements of `𝔤`, as in `WignerLemma`,
with the hypotheses written in the statement as

* `hsym`: `Σᵢ aᵢ ⊗ bᵢ = Σᵢ bᵢ ⊗ aᵢ`;
* `hinv`: `Σᵢ ([x, aᵢ] ⊗ bᵢ + aᵢ ⊗ [x, bᵢ]) = 0` for every `x ∈ 𝔤`.

For a nondegenerate invariant symmetric form `B` and dual bases `e_c`, `e^c` of `𝔤`, the family
`aᵢ = e_c`, `bᵢ = e^c` satisfies both. With dual bases `X_a` of `𝔭⁺` and `Y^a` of `𝔭⁻` for `B`,
and `k_m`, `k^m` of `𝔨`:

* `Ω_𝔨 = Σᵢ pr₀(aᵢ) pr₀(bᵢ) ∈ U(𝔨)` (`kCasimir`), which is `Σ_m k_m k^m`; its factors are the
  elements `pr₀(aᵢ)`, `pr₀(bᵢ)` of `𝔨` (`kFamily`);
* `Z = Σᵢ [pr₊(aᵢ), pr₋(bᵢ)] ∈ 𝔨` (`casimirBracket`), which is `Σ_a [X_a, Y^a]`, the element of
  `𝔭⁺` first.

*Action on `Λ^q 𝔭⁻`.* `𝔨` acts on `𝔭⁻` by the bracket (`minusBracket`), hence on `Λ^q 𝔭⁻` by
derivations. Dually, on functions of `q` arguments in `𝔭⁻`, `argumentDerivation D g` (module
`DolbeaultComplex`) is `(Y₁, …, Y_q) ↦ Σ_j g(Y₁, …, D Y_j, …, Y_q)`, that is `g ∘ D` with `D`
acting on `Λ^q`, so that `argumentDerivation D₂ (argumentDerivation D₁ g)` is `g ∘ (D₁ D₂)`.

## The statement

`MinusWedgeCasimirAnnihilationStatement`: under `hsym` and `hinv`, for every complex vector space
`M`, every `q` and every alternating map `f : (𝔭⁻)^q → M`,

`Σᵢ argumentDerivation (pr₀ bᵢ) (argumentDerivation (pr₀ aᵢ) f) + argumentDerivation Z f = 0`,

that is `f ∘ (Ω_𝔨 + Z) = 0` on `Λ^q 𝔭⁻`. Since an alternating map is a linear map on `Λ^q 𝔭⁻`
(universal property of the exterior power), this is the vanishing of `Ω_𝔨 + Z` on `Λ^q 𝔭⁻`. The
invariance of the Casimir data under `K` is not needed.

*Why it holds.* Write `Aᵢ = pr₀(aᵢ)`, `Bᵢ = pr₀(bᵢ)`, `Xᵢ = pr₊(aᵢ)` and `Uᵢ = pr₋(bᵢ)`.
For `Y′ ∈ 𝔭⁻`, project `hinv` at `x = Y′` by `pr₀ ⊗ pr₋`. Since `pr₀ [Y′, aᵢ] = [Y′, Xᵢ]` and
`pr₋ [Y′, bᵢ] = [Y′, Bᵢ]` (the eigenvalues add under brackets and `𝔭⁻` is abelian), this gives
`Σᵢ Aᵢ ⊗ [Bᵢ, Y′] = Σᵢ [Y′, Xᵢ] ⊗ Uᵢ`.

* *Diagonal terms.* Applying the bracket to this identity at `Y′ = Y` gives
  `Σᵢ [Aᵢ, [Bᵢ, Y]] = Σᵢ [[Y, Xᵢ], Uᵢ] = [Y, Z]` by the Jacobi identity and `[Y, Uᵢ] = 0`. So
  `Σᵢ [Aᵢ, [Bᵢ, Y]] + [Z, Y] = 0`: the terms of `Ω_𝔨 + Z` acting on a single slot vanish.
* *Cross terms.* On `Λ^q 𝔭⁻`, `q ≥ 2`, the remaining terms involve two distinct slots `j ≠ l`
  and the tensor `T(Y, Y′) = Σᵢ [Aᵢ, Y] ⊗ [Bᵢ, Y′]` with `Y = Y_j`, `Y′ = Y_l`. Bracketing the
  first factor of the identity above with `Y` on the right gives
  `T(Y, Y′) = Σᵢ [[Y′, Xᵢ], Y] ⊗ Uᵢ`, and `[[Y′, X], Y] = [[Y, X], Y′]` by the Jacobi identity
  and `[Y, Y′] = 0`, so `T(Y, Y′) = T(Y′, Y)`. Applying the flip to `hsym` gives
  `T(Y, Y′) = flip T(Y′, Y)`. Together, `T(Y, Y′)` is fixed by the flip, so an alternating map
  in the two slots `j`, `l` kills it (in characteristic `0`).

Both hypotheses are used for the cross terms: symmetry alone does not make `T` fixed by the
flip.

## Changes from the informal formulation

The informal statement "`Ω_𝔨 + Z` acts by zero on `Λ^i 𝔭⁻` for every `i`" is written dually, on
alternating maps with values in an arbitrary space, which avoids constructing the action of
`U(𝔨)` on the exterior power. The Casimir data are a general symmetric invariant family rather
than dual bases for a fixed form.

## Sources

This is the computation behind the Casimir identity for the `𝔭⁻`-cohomology of a pair with an
abelian nilradical; the vanishing of `Ω_𝔨 + Z` on `Λ^• 𝔭⁻` is the step that removes the action
on the exterior algebra from `d̄h + hd̄` (see `DolbeaultCasimirHomotopyStatement.md`). The
statement and its proof sketch above are derived for the Library's conventions.
