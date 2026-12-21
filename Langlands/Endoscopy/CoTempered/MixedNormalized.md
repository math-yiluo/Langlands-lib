# The induction side of the mixed comparison on `GL_N(E)`

This module concerns the induction side `MixedOperators.Normalized` of the comparison
`MixedTransition.Comparison` used in `MixedSign.Operators`. It proves two reductions of
that structure to statements about normalizing factors, proves that the normalizer of
the mixed comparison is eventually nonzero, and states, on the actual induced
representations of AGIKMS, that the induction side exists. It does not prove the two
statements `MixedNormalizedStatement` and `MixedNormalizedSingleStatement`.

The source is the proof of Proposition 4.5.2 in Atobe, Gan, Ichino, Kaletha, Mínguez,
Shin, *Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv 2410.13504), cited below as AGIKMS, in the part that realizes the twisted action
on `π_{ψ̂'} × Î_{ψ₀}` by a normalized intertwining operator.

## Reductions of the induction side

`MixedOperators.Normalized E θ a b S A` asks for families `middle z` on the middle term
and `diagonal z` on the submodule of the extension `E`, weakly holomorphic at `0`
(`MixedTransition.Regular`), such that `middle 0` intertwines the twist `θ` and induces
`A` on the quotient, `diagonal 0 = S`, and `a z • middle z (E.j x) = b z • E.j (diagonal z x)`
for `z ≠ 0` near `0`.

- `MixedOperators.Normalized.ofScaled` takes families `middle`, `diagonal` and a scalar
  function `v`, analytic at `0` with `v 0 = 1`, satisfying the conditions above with
  `b * v` in place of `b`, and returns the structure with diagonal family `v • diagonal`.
- `MixedOperators.Normalized.ofFactors` takes normalized families `middle`, `diagonal`
  with normalizing factors `rm`, `rd`: the unnormalized operators satisfy
  `rm z • middle z (E.j x) = rd z • E.j (diagonal z x)` near `0`, the factors satisfy
  `a * rd = b * v * rm` near `0` for some `v` analytic at `0` with `v 0 = 1`, and `rm`
  does not vanish near `0`. It reduces to `ofScaled`.

## The normalizer

`MixedSign.normalizer_eventually_ne_zero` proves that
`MixedSign.normalizer lift ψ μ X k A z ≠ 0` for all `z ≠ 0` near `0`. The normalizer is
the inverse of a finite product of the gamma factors `MixedCross.gamma`, and each factor
is eventually nonzero by `Parameter.normalizedGamma_eventually_ne_zero`. This is the
field `regular` of `MixedSign.Operators`.

## The models

- `MixedOperators.pairModel ha hb h P Q s t` is the normalized induction
  `P|det|^s × Q|det|^t` to `GL_N(E)` from the upper block parabolic of the ordered
  two-block shape `GeneralLinear.BlockShape.ofPair a b ha hb h`, `a + b = N`
  (`NormalizedIntertwining.induced` with blocks `P`, `Q` and exponents `s`, `t`).
- `MixedOperators.pairMap ha hb h P f` is the map `P × Q → P × Q'` at exponents `0`
  induced by the identity of `P` and an intertwining map `f : Q → Q'`
  (`NormalizedIntertwining.inducedBlockMap`).

## The statements

Both statements quantify over the data of `MixedOperatorsGLStatement` except its source
row and terminal sign: a `p`-adic field `F` with an extension `E` and `lift`, a
self-dual pair `ψ`, `μ`, a family `X` of A-parameters of common parity whose blocks
other than `X k` are tempered and whose block `X k` has the shape
`MixedOperators.Shape (X k)` of `φ₀ ⊠ S₂`, the pinned twist `σ`, `hσ` with `ψW`, a full
correspondence `c`, and the Arthur row `tgt` (`MixedOperators.ArthurRow`) of the swapped
family `fun j => swapRep (X j)`. In both the conclusion is

`Nonempty (MixedOperators.Normalized ext (glTwist σ (∑ j, d j) hσ) a b sub.action tgt.action)`

with `a = MixedSign.normalizer lift ψ μ X k (swapRep (X k))` and
`b = MixedSign.normalizer lift ψ μ X k (diagonalA (X k))`, the factors of
`MixedSign.Operators`. Here `sub` is an Arthur row of the family
`Function.update (fun j => swapRep (X j)) k (diagonalA (X k))`, so `sub.rep` is
`π_{ψ̂' ⊕ ψ₀ᴬ}` with Arthur's action, where `ψ̂'` collects the swapped blocks other than
`k` and `ψ₀ᴬ = diagonalA (X k)`; and `ext` is a nonsplit extension
(`MixedTransition.Extension`) of `tgt.rep` by `sub.rep`.

`MixedNormalizedStatement` treats a family over `Fin (m + 1)` with `m ≥ 1`. It adds Arthur
rows `hat` of `ψ̂' = fun j : Fin m => swapRep (X (k.succAbove j))`, `low` of the single
block `ψ₀ᴬ` and `base` of the single block `swapRep φ₀`, where `φ₀ = hX.base`. With
`e' = ∑ _ : Fin 1, hX.e` and `Î₀ = pairModel h₃ h₃ h₀ base.rep base.rep (-1/2) (1/2)`, the
middle term of `ext` is `pairModel h₁ h₂ h hat.rep Î₀ 0 0`, that is `π_{ψ̂'} × Î_{ψ₀}`.
The hypothesis on `ext` is that its inclusion is an isomorphism
`ι : sub.rep ≅ pairModel h₁ h₂ h hat.rep low.rep 0 0` followed by `pairMap h₁ h₂ h hat.rep j₀`
for an intertwining map `j₀ : low.rep → Î₀`.

`MixedNormalizedSingleStatement` treats a family over `Fin 1`, the single mixed block. There
the middle term of `ext` is `Î₀ = pairModel h₃ h₃ h₀ base.rep base.rep (-1/2) (1/2)` on
`GL_N(E)` itself, there is no hypothesis on the inclusion, and both normalizers are empty
products, equal to `1`.

### Correspondence with AGIKMS

In AGIKMS, `Î_{ψ₀} = π̂_{φ₀}|·|^{-1/2} × π̂_{φ₀}|·|^{1/2}` has length two, with
submodule `π_{ψ₀ᴬ}` and quotient `π_{ψ̂₀}`. Applying the Aubert involution to the
standard module of `π_{ψ₀}` gives an action `θ̂_W` on `Î_{ψ₀}` inducing Arthur's actions on
both constituents; this is the content of `MixedNormalizedSingleStatement`, with constant
families. For `m ≥ 1`, the normalized intertwining operator
`R̃_P(θ ∘ w, π̃_{ψ̂'} ⊠ π̃_{ψ̂₀})` for the maximal parabolic `P` of the shape
`(N', 2e)` extends to a meromorphic family on `π_{ψ̂'}|·|^{s'} × Î_{ψ₀}|·|^s`, holomorphic at
`(0, 0)` by Mœglin–Waldspurger (*Le spectre résiduel de GL(n)*, I.6.3, Lemma (ii)). It
realizes Arthur's action on `π_{ψ̂} = π_{ψ̂'} × π_{ψ̂₀}` and induces on
`π_{ψ̂'} × π_{ψ₀ᴬ}` the operator
`R̃_P(θ ∘ w, π̃_{ψ̂'} ⊠ π̃_{ψ₀ᴬ})` multiplied by
`γ_A(s, ψ̂' ⊗ ᶜψ̂₀, ψ_E) / γ_A(s, ψ̂' ⊗ ᶜψ₀ᴬ, ψ_E)` at `s = 0`. In `Normalized` this ratio is
`b / a`.

The conclusion is not automatic. A twisting operator on the middle term that induces
`A` on the irreducible quotient is unique, because the endomorphisms of the nonsplit
length-two middle term are scalars. Its restriction to `sub` is then a multiple `c • S` of
Arthur's action, and the structure exists exactly when `b / a` extends holomorphically to
`0` with value `c`.

### Formulation

- The blocks `low` and `base` are Arthur rows of one-block families, so their
  representations live on `GL` of `∑ _ : Fin 1, d k` and `∑ _ : Fin 1, hX.e`. The shapes
  are written with these sums. The positivity and sum identities `h₁`, `h₂`, `h`, `h₃`,
  `h₀` are binders; each has at most one proof, and for `m ≥ 1` all of them hold
  (`d k = 2e` follows from the trace condition of `MixedOperators.Shape` at the identity).
  For `m = 0` the binder `h₁ : 0 < ∑ j : Fin 0, _` cannot be supplied, and that case is
  `MixedNormalizedSingleStatement`.
- `S = sub.action` and `A = tgt.action` do not depend on the choice of `ι` or of `ext.q`:
  any two choices differ by a nonzero scalar, which commutes with these operators.
- Rescaling `j₀` rescales `ext.j`, and the conditions of `Normalized` are unchanged by a
  nonzero scalar on `ext.j`, so no scalar is needed in the hypothesis on the inclusion.

## Use

`MixedOperators.assemble` combines `MixedOperators.Signed ext θ r β S A` with
`MixedOperators.Normalized ext θ a b S A` into `MixedTransition.Comparison`, the field
`compare` of `MixedSign.Operators`. With `sub := sub.rep`, the middle term above and
`quot := tgt.rep`, the conclusion of either statement and
`MixedSign.normalizer_eventually_ne_zero` give the fields of `MixedSign.Operators` other
than the signed operator.
