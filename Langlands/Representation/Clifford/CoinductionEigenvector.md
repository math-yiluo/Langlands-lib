# Eigenvectors from an equivalence of coinduced representations

This internal module proves an abstract form of the Frobenius-reciprocity step
in the proof of Bushnell and Kutzko, *The admissible dual of GL(N) via compact
open subgroups* (1993), (8.1.5), printed pp. 269–270: an occurrence of one
representation `κP` of a subgroup `P` in a representation `ρ` of `Γ`, together
with an equivalence between the coinductions of `κP` and of a representation
`κJ` of another subgroup `J`, produces an occurrence in `ρ` of the character
through which `κJ` acts on a subgroup `H`. In the source, `κP` is the
restriction of a `β`-extension to `U¹(𝔅')J¹(β, 𝔄)`, `κJ` is a Heisenberg
representation of `J¹(β, 𝔄')`, the equivalence is Lemma (8.1.6), and `H` is
`H¹(β, 𝔄')` with the simple character as `χ`.

The module works with complex representations of arbitrary groups, with no
topology, and with the coinduction model of the Library and Mathlib:
`Representation.coind P.subtype κP` acts by right translation on the space
`coindV P.subtype κP` of functions `f : Γ → V` with `f (p * x) = κP p (f x)`.
Instead of a general Frobenius reciprocity, the module uses finite sums over
cosets, so `ρ` need not be finite-dimensional or smooth.

## Transfer

- `sum_out_mul_left`: for a finite-index subgroup `D` of a group `K` and a
  function `g` on `K` with `g (k * d) = g k` for `d ∈ D`, the sum of `g` over
  the chosen representatives `c.out` of the left cosets `c` of `D` does not
  change when the representatives are multiplied on the left by a fixed
  `k₀`. Left multiplication by `k₀` permutes the cosets, and `g` takes the
  same value at any two representatives of one coset.
- `coindTransfer P K κP ρ φ`, for a subgroup `K` with `P ∩ K` of finite index
  in `K` and a linear map `φ` from the space of `κP` to that of `ρ`, is the
  linear map `f ↦ ∑_c ρ (c.out) (φ (f (c.out)⁻¹))` on the coinduction, the
  sum running over the left cosets of `P ∩ K` in `K` (`coindTransfer_apply`).
- `coindTransfer_coind`: if `φ` intertwines `κP` and `ρ` on `P ∩ K`, the
  transfer is `K`-equivariant. Each summand is right-invariant under `P ∩ K`
  by the equivariance of `f` and the intertwining property of `φ`, and
  `sum_out_mul_left` with `k₀ = k⁻¹` reindexes the sum.
- `coindTransfer_extendByZero`: under the same hypothesis, the transfer sends
  the extension by zero `extendByZero P κP u` of the module
  `Langlands.Representation.Clifford.Coinduction` to `φ u`. Only the coset of
  `1` contributes, since the extension by zero vanishes off `P`.

## Eigenvectors

`exists_eigenvector_of_coind_equiv` assumes:

- subgroups `P`, `J`, `K` of `Γ`, with `P ∩ K` of finite index in `K` and `J`
  of finite index in `Γ`, and `Γ = K J`: every element is `k * j` with
  `k ∈ K` and `j ∈ J`;
- an equivalence `E` between the coinductions of `κP` and of `κJ` to `Γ`;
- a subgroup `H ≤ J ∩ K` on which `κJ` acts by scalars, `κJ h = χ h • 1`;
- a nonzero linear map `φ` from the space of `κP` to that of `ρ`
  intertwining on `P ∩ K`.

It concludes that `ρ` has a nonzero vector `v` with `ρ h v = χ h • v` for all
`h ∈ H`.

The proof composes the transfer with the inverse of `E` to obtain a
`K`-equivariant map `Ψ` from the coinduction of `κJ` to `ρ`. The map `Ψ` is
nonzero: for `u` with `φ u ≠ 0`, it sends `E (extendByZero P κP u)` to
`φ u`. By the decomposition `sum_coind_extendByZero` of a function in the
coinduction of `κJ` into translates of extensions by zero over the right
cosets of `J`, some translate `q.out⁻¹ • extendByZero J κJ (f q.out)` has a
nonzero image. Writing `q.out⁻¹ = k * j` with `k ∈ K` and `j ∈ J`, the
equivariance of `Ψ` under `K` and of extension by zero under `J` show that
`v = Ψ (extendByZero J κJ w)` is nonzero, where `w = κJ j (f q.out)`. For
`h ∈ H`, the vector `h • extendByZero J κJ w` is the extension by zero of
`κJ h w = χ h • w`, and `K`-equivariance of `Ψ` gives `ρ h v = χ h • v`.
