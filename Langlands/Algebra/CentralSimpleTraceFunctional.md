# Trace-like functionals on central simple algebras

This module studies linear functionals `g` that vanish on commutators (`g (x y) = g (y x)`).
On a full matrix algebra `M_n(Λ)` over a field, such a `g` is a scalar multiple of the trace, in
every characteristic. On a central simple `K`-algebra of reduced degree `deg`, it satisfies
`deg · g = g(1) · Trd`. When `K` has characteristic zero, `deg` is invertible in `K`, so `g` is
recovered from its value at `1` as `g = (g(1) / deg) · Trd`. Without this hypothesis the values
on the centre need not determine `g`. For example, on `M_2(𝔽_2)` the zero functional and the
matrix trace both vanish on commutators and agree on every scalar matrix, but differ at `E_{11}`.
The module ends with the descent of such a functional through a finite separable extension of
the centre, again in characteristic zero.

## Main declarations

- `exists_eq_mul_trace_of_map_mul_comm`: a linear functional `g` on `M_n(Λ)`, `Λ` a field, with
  `g (X Y) = g (Y X)` is `c · tr` for some `c ∈ Λ`.
- `baseChangeFunctional`: the `Λ`-linear extension `Λ ⊗ B → Λ` of a `K`-linear functional on a
  `K`-algebra `B`; it still vanishes on commutators (`baseChangeFunctional_mul_comm`).
- `reducedDegree_mul_eq_mul_reducedTrace`: on a central simple `K`-algebra `B` of reduced degree
  `deg`, a `K`-linear functional vanishing on commutators satisfies `deg · g = g(1) · Trd`.
- `traceDualEquiv`: the trace duality `K ≃ Hom_F(K, F)`, `c ↦ (k ↦ Tr_{K/F}(c k))`, for `K / F`
  finite separable.
- `traceFunctionalConstant F K B f`: `deg⁻¹` times the trace dual of `k ↦ f (k • 1)`.
- `eq_trace_mul_reducedTrace` (**trace descent**): if `K / F` is finite separable, `K` has
  characteristic zero and `f : B → F` is `F`-linear and vanishes on commutators, then
  `f x = Tr_{K/F}(c · Trd x)` with `c = traceFunctionalConstant F K B f`.
- `traceFunctionalConstant_congr`: the constant depends only on `k ↦ f (k • 1)` and on the
  reduced degree.

## Proofs

On `M_n(Λ)`, the identities `g(E_{ij}) = g(E_{ik} E_{kj}) = g(E_{kj} E_{ik})` force `g` to vanish
off the diagonal and to take the same value on all diagonal units, so `g = g(E_{11}) · tr`. For a
central simple `B`, a splitting field `Λ` with `Λ ⊗_K B ≅ M_{deg}(Λ)` turns the base change of `g`
into a multiple of the trace, which restricts to the reduced trace on `B`. Evaluating at `1` gives
`deg · g = g(1) · Trd`, in every characteristic. For the descent, write `f(x) = φ_x` with
`φ_x(k) = f(k • x)`, a `K`-linear functional in `x` after trace duality (`traceDualFunctional`),
and apply the previous identity to it. Characteristic zero makes `deg` nonzero in `K`, so one can
divide by `deg`; evaluating at `k = 1` then gives the formula. In `traceFunctionalConstant` the
factor `deg⁻¹` is Lean's field inverse, which is `0` when `deg` vanishes in `K`. The descent
formula is proved only under the characteristic-zero hypothesis.

## Origin

These are standard facts on central simple algebras: every linear form vanishing on commutators
of a central simple algebra is a multiple of the reduced trace (N. Bourbaki, *Algèbre*, Chapitre 8, 2012, §17, no. 3, Proposition 5, pp. 336–338), together with the nondegeneracy of the trace form of a finite separable extension. This
module does not prove that general statement. It proves the identity `deg · g = g(1) · Trd`, and
in characteristic zero the explicit formula obtained by dividing by `deg`.
