# Arthur's normalizing factors from Weil–Deligne data

This module defines Arthur's normalizing factors for same-Levi intertwining operators,
following J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, (2.3.1) and (2.3.3),
pp. 79–80. For parabolic subgroups `P, P'` with Levi factor `M` and a parameter `φ` of `M`
twisted by `λ`, Arthur sets
\[
r_{P'|P}(\varphi_\lambda) = L(0, \rho^\vee_{P'|P}\circ\varphi_\lambda)\,
\delta(\rho^\vee_{P'|P}\circ\varphi_\lambda, \psi_F)^{-1}\,
L(1, \rho^\vee_{P'|P}\circ\varphi_\lambda)^{-1},
\qquad \delta(\rho, \psi) = \varepsilon(0, \rho, \psi)\,\varepsilon(1/2, \rho, \psi)^{-1},
\]
where `ρ_{P'|P}` is the adjoint representation of `ᴸM` on
`n̂_{P'} / (n̂_{P'} ∩ n̂_P)` and `ρ^∨_{P'|P}` is its contragredient ((2.3.2), p. 80). The
quotient is the direct sum of `n̂_{P'} ∩ 𝔩̂` over the root Levi subgroups `L ⊋ M` separating
`P` and `P'` (see `separatingLevis`). In such an `L` the parabolic subgroups `P ∩ L` and
`P' ∩ L` are opposite. The invariant form on the dual Lie algebra therefore identifies the
contragredient of `n̂_{P'} ∩ 𝔩̂` with `n̂_P ∩ 𝔩̂`. So `ρ^∨_{P'|P}` is the direct sum of the
`β`-weight spaces of the dual Lie algebra over the separating `L` and the weights `β` of the
split centre of the dual Levi on `n̂_P ∩ 𝔩̂`. `L`-factors and `ε`-factors are multiplicative in
direct sums, so `r_{P'|P}` is a product of rank-one factors, one for each pair `(L, β)`.

All declarations are in the namespace `ArthurNormalization`.

## Conventions

`Conventions F E`, for a p-adic field `F` and an extension `E` in its common closure, holds
the data that fix the local factors:

- a reciprocity family `e` and a local-constant assignment `ε` with `IsSystem F e ε`, which
  determine the epsilon factors `conditionalEpsilonValue`;
- an additive character `ψ` of `E` and its self-dual Haar measure `μ`
  (`SelfDualMeasure F E ψ`);
- a geometric Frobenius `Φ`.

The `L`-factor of a Weil–Deligne pair `A` is `pairL F E A Φ`: the inverse of the Euler
denominator of `Φ` acting on the inertia invariants of the kernel of the monodromy
(`WeilDeligne.kernelOperator`), as a function of `s`; its value at a pole has no
significance. The epsilon factor
`conditionalEpsilonValue F e ε hε E ψ μ A hA Φ s` is the epsilon factor of the underlying
Weil representation with respect to `ψ` and `μ`, times the monodromy correction.

## Rank-one factors

`rankOneFactor C A hA s` is Arthur's factor for `ρ_s = A ⊗ |·|^s`:
\[
L(0,\rho_s)\,\delta(\rho_s,\psi)^{-1}\,L(1,\rho_s)^{-1}
= \frac{L(s, A)\,\varepsilon(s + 1/2, A, \psi)}{\varepsilon(s, A, \psi)\,L(1 + s, A)},
\]
using `L(s', ρ_s) = L(s' + s, A)` and `ε(s', ρ_s, ψ) = ε(s' + s, A, ψ)`. It is a function of
`s ∈ ℂ`; away from the poles of `L(s, A)` and `L(1 + s, A)` it is the meromorphic function
above, and its values at those poles have no significance.

`rankOneFactor_eq_of_equiv`: equivalent pairs (`WeilDeligneRepresentation.Equiv`, which
includes the monodromy) have the same rank-one factor. The proof uses
`Parameter.pairL_eq_of_equiv` and `conditionalEpsilonValue_eq_of_equiv`.

## Weight data

`WeightData F E G W ι` holds, for a Levi subgroup `M` of `G`, dual weights in a type `W` and
twist parameters `λ : ι → ℂ`:

- `weights L H : Finset W`: the weights `β` of `n̂_H ∩ 𝔩̂`, for a root Levi subgroup
  `L ⊋ M` and a parabolic subgroup `H` of `L` with Levi factor `M`;
- `pair β : Pair F E` with `cont β` (continuity of its Weil representation): the
  Weil–Deligne pair `ρ_β ∘ φ`, the adjoint action of the parameter on the `β`-weight space;
- `exponent β λ : ℂ`: the exponent `s` with `ρ_β ∘ φ_λ = (ρ_β ∘ φ) ⊗ |·|^s`.

The structure holds the data only. Whether `weights`, `pair` and `exponent` come from a
given parameter on a given model is a property of the data and is not part of the
structure. For the matrix models of `ClassicalMatrixParameter`, `W` is `Weight n` and the
pair at `β` is the restriction of the adjoint pair `A` to `ClassicalMatrix.fibre L R ξ β`.

## Normalizing factors

- `leviFactor C Δ λ L H H'` is `∏_{β ∈ Δ.weights L H} rankOneFactor C (Δ.pair β) _ (Δ.exponent β λ)`,
  the factor `r^L_{H'|H}(φ_λ)` of the root Levi subgroup `L`. For a separating `L`, `H` and
  `H'` are opposite in `L`. Then `n̂_{H'} ∩ 𝔩̂` is the whole quotient, and its contragredient
  is the sum of the weight spaces of `n̂_H ∩ 𝔩̂`. The value does not depend on `H'`.
- `normalizingFactor std M C Δ λ Q Q'` is `rootFactorProduct std M (leviFactor C Δ λ) Q Q'`,
  the product of `r^L_{Q'∩L|Q∩L}(φ_λ)` over the root Levi subgroups `L` separating `Q` and
  `Q'`. The arguments `Q Q'` follow the order of `SameLeviFamily`, so this is
  `r_{Q'|Q}(φ_λ)`. For fixed `std`, `M`, `C` and `Δ` it is a function
  `(ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ`.

`ArthurNormalizingFactorStatement` states that these factors are multiplicative along
additive chamber distances and unchanged under Weyl lifts that transport the weight data.
