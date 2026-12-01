# Compact conjugation averages on `GL_n`

## Statement

Let `F` be a nonarchimedean local field, `T` a rational maximal torus of
`GL_n(F)`, `D` the Weyl discriminant with the residue-normalized absolute
value, and `μG` a Haar measure on `GL_n(F)` for a Borel measurable
structure. Fix compact sets `S` in `T` and `K` in `GL_n(F)`, and a
nonempty compact open set `U` in the invertible upper triangular subgroup.
`GeneralLinearCompactConjugationAverageStatement` asserts a compact set
`Ω` in `GL_n(F)` and a constant `C ≥ 0` with the following property. For
every `t ∈ S` with `D(t) ≠ 0` and every measurable `φ : GL_n(F) → [0, ∞]`
with `φ(p y) = φ(y)` for all `p ∈ U` and all `y`,

```
∫_K φ(k⁻¹ t k) dμG(k) ≤ (C / √|D(t)|) ∫_Ω φ dμG.
```

The constant and the set `Ω` do not depend on `t` or `φ`.
`generalLinearCompactConjugationAverage` proves the proposition.

This is the first estimate in the proof of Theorem 4 of Harish-Chandra,
*A submersion principle and its applications* (1981), §5, printed
pp. 101–102, for `GL_n`. There the pushforward density `f_γ` of the
product of the conjugation map and the minimal parabolic enters through its
supremum `β(γ)`, and the proof bounds a conjugation average by `β(γ)`
times an integral over a fixed compact set. Here the constant
`C |D(t)|^{-1/2}` takes the place of `β(γ)`, uniformly for `t ∈ S`. The
upper triangular factor multiplies on the left, while in Harish-Chandra it
multiplies on the right. The discriminant is that of Clozel, *Invariant
harmonic analysis on the Schwartz space of a reductive p-adic group*
(1991), printed p. 105.

## Proof

Take additive Haar measures `μU` on the upper triangular matrices and `μM`
on all `n × n` matrices. `generalLinearTriangularConjugationMeasure`
supplies a constant `C₁ ≥ 0`. For regular `t ∈ S`, the pushforward of `μU × μM`
restricted to the raw entries of `U × K` under `(Y, X) ↦ Y X⁻¹ t X` is at
most `C₁ |D(t)|^{-1/2} μM`.

A private comparison lemma uses `unitHaarDensity`. Pulled back to the
units, the additive Haar measure of a finite-dimensional algebra becomes a
Haar measure after multiplication by a positive continuous density. By
uniqueness of Haar measure, `μG` is a positive multiple of this measure. On
a compact set the density is bounded above and is bounded below by a positive constant.
Hence `μG` restricted to a compact set lies between two positive multiples
of the pulled-back additive measure.

Let `Ω` be the compact image of `U × S × K` under `(p, t, k) ↦ p k⁻¹ t k`.
Extend `φ` by zero from the invertible matrices to all matrices, which
gives a measurable function `ψ`. The proof then has four steps.

1. The upper comparison on `K` bounds `∫_K φ(k⁻¹ t k) dμG` by a constant
   times the additive integral of `X ↦ ψ(X⁻¹ t X)` over the matrices of `K`.
2. The raw entries of `U` form a set of positive finite additive measure,
   since the entry map of the upper triangular subgroup is an open
   embedding. The invariance `φ(p y) = φ(y)` for `p ∈ U` therefore shows
   that this measure times the additive integral in step 1 equals the
   integral of `ψ` against the pushforward measure above.
3. The pushforward is concentrated on the matrices of `Ω`, and the bound
   for it gives at most `C₁ |D(t)|^{-1/2}` times the additive integral of
   `ψ` over the matrices of `Ω`.
4. The lower comparison on `Ω` turns this additive integral into at most
   a constant times `∫_Ω φ dμG`.

Multiplying the constants of the four steps gives `C`.
