# Compatible isomorphisms of truncations and adic completions

The module `Langlands.RingTheory.AdicQuotientSystem` compares adic
completions through their truncations. The `I`-adic completion of a ring
`A` (Mathlib's `AdicCompletion I A`) is the ring of compatible sequences in
the quotients `A ⧸ I ^ n`. So a compatible family of isomorphisms of these
quotients gives an isomorphism of completions. The module packages such
families and the constructions that produce them. It is used for the base
change of ordinary double points in
`Langlands.AbelianScheme.NodeCompletionBaseChange`.

## The structure

For a commutative ring `R`, `R`-algebras `A` and `B` and ideals
`I ⊆ A`, `J ⊆ B`, a `QuotientPowEquiv R I J` consists of `R`-algebra
isomorphisms `equiv n : A ⧸ I ^ n ≃ₐ[R] B ⧸ J ^ n` for all `n`. They are
compatible with the reduction maps `A ⧸ I ^ n → A ⧸ I ^ m` and
`B ⧸ J ^ n → B ⧸ J ^ m` for `m ≤ n` (field `compat`).

## Constructions

- `refl`, `symm` and `trans`: the identity, inverse and composite systems.
- `ofEq`: equal ideals.
- `ofBijective`: an `R`-algebra map `f : A →ₐ[R] B` with `I.map f = J`
  whose induced maps `quotientPowMap f _ n : A ⧸ I ^ n → B ⧸ J ^ n` are
  bijective.
- `ofAlgEquiv` and `ofAlgEquivOfMapEq`: an `R`-algebra isomorphism `e`,
  with `I` and `I.map e`, or with `I` and any `J` equal to `I.map e`.
- `baseChange S φ`: for an `R`-algebra `S`, a system `φ` for `I` and `J`
  gives a system over `S` for the extended ideals of `S ⊗[R] A` and
  `S ⊗[R] B`. At level `n` it is the composite of
  `tensorQuotientPowEquiv`, that is
  `(S ⊗[R] A) ⧸ (I · (S ⊗[R] A)) ^ n ≃ₐ[S] S ⊗[R] (A ⧸ I ^ n)` (built from
  Mathlib's `Algebra.TensorProduct.tensorQuotientEquiv`), with
  `S ⊗ φ.equiv n` and the inverse comparison for `J`.
- `ofLocalization p Aₚ`: for a maximal ideal `p` of `A` and a localization
  `Aₚ` of `A` at `p`, the system of `p` and the maximal ideal of `Aₚ`. Its
  levels are the bijections `A ⧸ p ^ n → Aₚ ⧸ 𝔪 ^ n` of Mathlib's
  `IsLocalization.AtPrime.equivQuotMaximalIdealPow`.
- `ofAdicCompletion O`: for a noetherian local ring `O`, the system of the
  maximal ideal `𝔪` of `O` and the maximal ideal of its completion `Ô`.
  The lemma `ker_evalₐ_eq_pow` shows that the kernel of the evaluation
  `Ô → O ⧸ 𝔪 ^ n` is `(𝔪 Ô) ^ n`. It follows from `AdicCompletion.ker_evalₐ_eq_map_powFLT` and `Ideal.map_pow`, using
  `AdicCompletion.pow_smul_top_eq_ker_eval` (Stacks Project, Tag 05GG (2)),
  and `AdicCompletion.maximalIdeal_eq_map` identifies `𝔪 Ô` with the
  maximal ideal of `Ô`. So `O ⧸ 𝔪 ^ n → Ô ⧸ 𝔪̂ ^ n` is bijective.

## Completions

`adicCompletionMap φ` is the map of completions obtained from Mathlib's
`AdicCompletion.liftAlgHom` applied to the composites of the evaluations
with `φ.equiv n`. The lemma `FormallySmoothLocalCompletion.factor_evalₐ` (compatibility of the evaluations
of a completion with the reduction maps) gives the required compatibility.
The lemmas `evalₐ_adicCompletionMap` and `evalₐ_adicCompletionEquiv`
compute its evaluations. `adicCompletionEquiv φ` applies `FormallySmoothLocalCompletion.adicCompletionAlgEquiv`
to `φ.equiv` and `φ.compat`. It gives the isomorphism
`AdicCompletion I A ≃ₐ[R] AdicCompletion J B` with inverse
`adicCompletionMap φ.symm`; both composites are the identity because
elements of a completion are determined by their evaluations
(`AdicCompletion.ext_evalₐ`). When `B` is `J`-adically complete,
`completeEquiv φ : AdicCompletion I A ≃ₐ[R] B` composes it with the inverse
of Mathlib's `AdicCompletion.ofAlgEquiv`.
