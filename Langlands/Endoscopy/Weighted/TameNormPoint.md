# The inertia family of the chosen root in a Kummer field

Let `F` be a nonarchimedean local field with a field frame `A` (uniformizer `ϖ`)
and a tame frame `B` choosing compatible roots `ϖ_n = B.root n` of `ϖ` for `n`
prime to the residue characteristic. Let `E_n = F(μ_n, ϖ_n)` be the Kummer field
`B.kummerField n`, and let `H = Gal(E_n/F(μ_n))` be the subgroup
`B.kummerInertia n` of `Gal(E_n/F)`, of order `n`.

The module defines the family `Q : Gal(E_n/F) → E_nˣ` with `Q(r) = r(ϖ_n)` for
`r ∈ H` and `Q(r) = 1` otherwise (written additively, as
`Additive E_nˣ`). It shows the two properties that the Library's explicit
unramified torus value `ArithmeticComparison.frobenius_value` asks of such a
family:

- equivariance under inertia: for `i` in the inertia subgroup of `Gal(Ω/F)`,
  `Q(i|_{E_n} · r) = i|_{E_n}(Q(r))`. Here `i|_{E_n}` lies in `H`, since inertia
  fixes the roots of unity of order prime to `p`, so `r` and `i|_{E_n} · r` lie in
  `H` together;
- valuation: the product `∏_r Q(r) = ∏_{r ∈ H} r(ϖ_n)` has the valuation of `ϖ`.
  Every conjugate `r(ϖ_n)` has the valuation of `ϖ_n`, there are `n` of them, and
  `ϖ_n ^ n = ϖ`.

These are the inputs for producing, from a cocharacter of a torus split over
`E_n`, a point of the torus over the maximal unramified extension with the
expected Kottwitz invariant.

## Lean

- `FieldFrame.uniformizerUnit A`: the uniformizer as a unit of `F`, using
  `FieldFrame.uniformizer_ne_zero A` from [TameRootNonzero](TameRootNonzero.md).
- `FieldFrame.normalizedUnitOrder_uniformizerUnit A`: that unit has normalized
  order `1`.
- `TameFrame.kummerRootUnit B n`: the chosen root `ϖ_n` as a unit of `E_n`,
  using `TameFrame.root_ne_zero B n` from the same module.
- `TameFrame.inertiaFamily B n r`: the family `Q` above.
- `TameFrame.inertiaFamily_equivariant B n i r`: the equivariance property, in the
  form of the hypothesis on the family in `ArithmeticComparison.frobenius_value`.
- `TameFrame.inertiaFamily_valuation B n`: the valuation of the product of the
  family, measured by `sepClosureValuation F` on the separable closure, equals that
  of the uniformizer.

## Proof notes

Equivariance splits on whether `r ∈ H`. Since `i|_{E_n} ∈ H`
(`TameFrame.restrictNormal_mem_kummerInertia`), `r ∈ H` exactly when
`i|_{E_n} · r ∈ H`; in the first case both sides are `(i|_{E_n} · r)(ϖ_n)`, in
the second both are `1`.

For the valuation, the product is taken through the monoid homomorphism
`u ↦ v(u)` from `E_nˣ` to the nonnegative reals. Each factor with `r ∈ H` has
value `v(ϖ_n)`, because `r(ϖ_n)` is the image of `ϖ_n` under a lift of `r` to
`Ω` (`TameFrame.liftNormal_kummer`) and the valuation on `Ω` is invariant under
automorphisms (`CompositumUniformizer.sepClosureValuation_map`). The other factors
are `1`. Since `H` has `n` elements (`TameFrame.card_kummerInertia`), the product
is `v(ϖ_n)^n = v(ϖ_n^n) = v(ϖ)`.
