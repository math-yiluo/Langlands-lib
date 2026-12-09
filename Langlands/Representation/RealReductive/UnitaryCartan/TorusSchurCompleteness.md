# Completeness of the Schur functions on the compact torus

Module `Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompleteness`.

This module defines the Schur functions of families of integral weights as functions of the
angle coordinates of the diagonal torus of `∏_{i ∈ ι} U(n)`, and the period box of these
coordinates, and states, without proving it, that the Schur functions of the dominant weights are
complete among the Weyl-invariant integrable functions on the box.

## Setting

`TorusAngles ι n = ι × Fin n → ℝ` (module `Langlands.Representation.RealReductive.UnitaryCartan`)
are the angle coordinates, and `circlePoint x = exp(i x)`. The Weyl group
`UnitaryWeylGroup ι n = ι → Equiv.Perm (Fin n)` acts by
`permuteUnitaryAngles w θ = fun (i, a) => θ (i, w i a)` (module
`Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses`). Integrals are for Lebesgue
measure `volume` on `ι × Fin n → ℝ`.

## Definitions

- `unitaryAngleBox ι n`: the box `[0, 2π)^{ι × Fin n}`, a fundamental domain for the lattice
  `2π ℤ^{ι × Fin n}`.
- `torusLastWeight μ : ℤ` for `μ : Fin n → ℤ`: the entry `μ_{n-1}`, and `0` if `n = 0`. For a
  non-increasing `μ` it is the smallest entry, and `μ - torusLastWeight μ` is a partition with at
  most `n` parts.
- `torusSchurValue ι n λ θ` for `λ : ι → Fin n → ℤ`: with `z_{i,a} = circlePoint (θ (i, a))` and
  `m_i = torusLastWeight (λ i)`,

  `s_λ(θ) = ∏_i (∏_a z_{i,a})^{m_i} · s_{λ_i - m_i}(z_{i,0}, …, z_{i,n-1})`,

  where `s_μ` is the Jacobi–Trudi determinant `jacobiTrudi ℂ μ = det(h_{μ_a - a + b})_{a,b}`
  (module `Langlands.Representation.Whittaker.Spherical`) evaluated at the `z_{i,a}`. For
  non-increasing `λ_i` this is the Schur polynomial of the partition `λ_i - m_i` (Macdonald,
  *Symmetric Functions and Hall Polynomials*, 2nd ed., I.(3.4)), and the factor `i` is the
  character of the irreducible representation of `U(n)` of highest weight `λ_i` at the diagonal
  matrix `diag(z_{i,0}, …, z_{i,n-1})` (Weyl's character formula).

## The statement

`TorusSchurCompletenessStatement ι n` says: let `h : TorusAngles ι n → ℂ` be integrable on
`unitaryAngleBox ι n` and invariant under the Weyl group (`h (permuteUnitaryAngles w θ) = h θ`
for all `w` and `θ`). If

`∫_{unitaryAngleBox ι n} h(θ) · conj(s_λ(θ)) dθ = 0`

for every family `λ` of non-increasing integral weights, then `h = 0` almost everywhere on
`unitaryAngleBox ι n`.

## Mathematical origin

This is the completeness of the irreducible characters of the compact group `∏_i U(n)` among
class functions (Weyl), written on the diagonal torus. The following outline explains why the
statement holds; this module does not prove it.

1. Algebra: for each `i`, the Schur polynomials `s_μ` of the partitions `μ` with at most `n`
   parts form a basis of the symmetric polynomials in `n` variables (Macdonald, I.3), so the
   functions `(z_1 ⋯ z_n)^m s_μ`, i.e. the `s_λ` of the non-increasing `λ ∈ ℤ^n`, span the
   symmetric Laurent polynomials; products over `i` then span the Laurent polynomials in all the
   `z_{i,a}` that are invariant under the Weyl group. Hence, for every `k ∈ ℤ^{ι × Fin n}`, the
   Weyl symmetrization `∑_w exp(i ⟨w k, θ⟩)` is a finite linear combination of the `s_λ`.
2. Invariance: the Weyl permutations preserve the box and Lebesgue measure, and `h` is invariant,
   so the Fourier coefficient `ĥ(k) = ∫_box h(θ) exp(-i ⟨k, θ⟩) dθ` satisfies
   `ĥ(w k) = ĥ(k)`. By step 1 and the hypothesis, `∑_w ĥ(w k) = |W| ĥ(k) = 0`.
3. Uniqueness: an integrable function on the torus `ℝ^N / 2π ℤ^N` all of whose Fourier
   coefficients vanish is zero almost everywhere (the uniqueness theorem, proved by Fejér
   summation; Katznelson, *An Introduction to Harmonic Analysis*, Chapter I, §2, for one
   variable). Applied to `h` restricted to the box, this gives `h = 0` almost everywhere on the
   box.
