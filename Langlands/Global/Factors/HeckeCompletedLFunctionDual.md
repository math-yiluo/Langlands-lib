# The completed L-function of the inverse of a Hecke character

Module `Langlands.Global.Factors.HeckeCompletedLFunctionDual`.

## Mathematics

Let `χ` be a Hecke character of a number field `K` and `Λ` a completed L-function of `χ` in the
sense of `HeckeCharacter.IsCompletedLFunction`. Thus `Λ` is meromorphic on `ℂ`, and on a right
half-plane the Euler product of the finite local factors of `χ` equals `Λ` times the product of
the denominators of its archimedean local factors. Hecke's functional equation, in the form of
Tate, *Number theoretic background* (1979), Theorem 3.5.3, gives a completed L-function `Λ^∨` of
`χ⁻¹` and an entire, nowhere-vanishing epsilon factor `ε` with `Λ(s) = ε(s) Λ^∨(1 - s)`. A
completed L-function is determined only off a discrete set (its values at poles and removable
singularities are not fixed), so this identity holds off a discrete set.

**Theorem** (`HeckeCharacter.IsCompletedLFunction.exists_inv_one_sub`). For every real `τ` there
are a completed L-function `Λ'` of `χ⁻¹` and an entire function `e` such that at every `z` with
`τ < Re z` at which `Λ` is holomorphic, `Λ'` is holomorphic at `1 - z` and
`Λ'(1 - z) = e(z) Λ(z)`.

The function `e` is `ε⁻¹`. The half-plane bound `τ` is needed because `Λ'` must keep the values
fixed by the Euler product of `χ⁻¹` on a right half-plane, where `Λ` at `1 - u` has no control
over them.

Two auxiliary results are stated for general functions.

- `eventuallyEq_codiscrete_of_mul_eq_on_right` shows that if `f` and `g` are meromorphic on `ℂ`, `d` is
  meromorphic with nonzero germs (`NonzeroMeromorphic`), and `f s · d s = g s · d s` on a right
  half-plane, then `f = g` off a discrete set.
- `eventually_codiscrete_one_sub` shows that a property holding off a discrete set holds at `1 - s` off a
  discrete set.

## Proof

The proof applies `heckeGlobalFunctionalEquation_proof` to `χ` with the additive character
`standardGlobalAdditiveCharacter K`, the archimedean data of `nonempty_heckeArchData`, and the
presentations `dR`, `dC` of the archimedean components of `χ` that come with `Λ`. This choice
makes the archimedean denominators of the functional equation equal to those in the Euler
product of `Λ`. It yields `Λ₁`, `Λ^∨`, a finite set `S` of places and the identity
`Λ₁(s) = E(s) Λ^∨(1 - s)` off a discrete set, where
`E(s) = ∏_{v ∈ S} ε_v(s) · ε_∞(s)`. The factor `E` is entire and nowhere zero. For the finite factors this follows
from `finiteEpsilon_differentiable` and `finiteEpsilon_ne_zero`. For the archimedean factors it follows from
`differentiable_epsilon` and the fact that they are units.

Both `Λ` and `Λ₁` multiplied by the archimedean denominator equal the same Euler product on a
right half-plane. The denominator is a nonzero meromorphic function
(`nonzeroMeromorphic_heckeInfiniteDenominator`), so `Λ = Λ₁` off a discrete set by
`eventuallyEq_codiscrete_of_mul_eq_on_right`. That lemma cancels the denominator near a point of
the half-plane and then uses the identity theorem for meromorphic functions on `ℂ`.

Put `e = E⁻¹` and define

`Λ'(u) = e(1 - u) Λ(1 - u)` if `Λ` is holomorphic at `1 - u` and `Re u < 1 - τ`,
and `Λ'(u) = Λ^∨(u)` otherwise.

- Off a discrete set `Λ' = Λ^∨` because `Λ(1 - u) = Λ₁(1 - u) = E(1 - u) Λ^∨(u)`. Hence `Λ'` is
  meromorphic on `ℂ`.
- On the half-plane `Re u > max(σ, 1 - τ)`, where the Euler product of `χ⁻¹` converges,
  `Λ' = Λ^∨`. So `Λ'` is a completed L-function of `χ⁻¹`, with the archimedean data of `χ⁻¹`
  from `nonempty_heckeArchData`.
- If `τ < Re z` and `Λ` is holomorphic at `z`, then both conditions of the first case hold for
  all `u` near `1 - z`. There `Λ'` equals the holomorphic function `u ↦ e(1 - u) Λ(1 - u)`, and
  at `u = 1 - z` its value is `e(z) Λ(z)`.
