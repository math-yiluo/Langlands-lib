# Finite generation of adic étale cohomology: proof

This module proves
`Langlands.Cohomology.DivisibleSystem.EtaleAdicFiniteGenerationStatement`
(module `Langlands.Cohomology.DivisibleSystem.EtaleAdicFiniteGenerationStatement`) as the
theorem `Langlands.Cohomology.DivisibleSystem.etaleAdicFiniteGenerationStatement`. It holds at
the statement's universe parameters, for every scheme `X`, every commutative ring `R` complete
for the ideal `(ℓ)`, and both derived-category instances, with no further hypothesis:

> for an `ℓ`-divisible system `T` of étale sheaves of `R`-modules on `X` such that every
> `H^q(X, T_m)` is finite, the module `H^q = lim_m H^q(X, T_m)` is `ℓ`-adically complete and
> finitely generated over `R` for every `q`, and every reduction sequence
> `etaleReductionSequence X R T r q` is short exact.

This is J. S. Milne, *Étale Cohomology* (1980), Chapter V, Lemma 1.11, printed pp. 165–166
(source details in the statement's Markdown). The Lean proof follows the argument of Milne's
proof and of the statement's Markdown: the reductions `H^q / ℓ^r H^q` embed in the finite modules
`H^q(X, T_r)`, and an `ℓ`-adically separated and complete module with finite reduction modulo
`ℓ` is finitely generated.

All declarations are in the namespace `Langlands.Cohomology.DivisibleSystem`.

## Inputs

From the Library:

- `etaleReductionSequence`, `etaleReductionSequence_shortExact`,
  `reductionπ_derivedAdicReductionSequence_f` (module
  `Langlands.Cohomology.DivisibleSystem.DerivedReductionSequence`): the reduction sequence
  `0 ⟶ H^q / ℓ^r ⟶ H^q(X, T_r) ⟶ H^(q+1)[ℓ^r] ⟶ 0` is short exact when every `H^q(X, T_m)` is
  finite, given `MittagLefflerShortExactLimitStatement R`; its first map composed with the
  reduction `H^q ⟶ H^q / ℓ^r` is the limit projection to `H^q(X, T_r)`.
- `MittagLefflerLimit.mittagLefflerShortExactLimitStatement`, `MittagLefflerLimit.limitMk` and
  `MittagLefflerLimit.limit_π_limitMk` (module
  `Langlands.Cohomology.InverseLimit.MittagLefflerShortExactLimit`): the proof of
  `MittagLefflerShortExactLimitStatement R`, and the element of a limit of modules with
  prescribed compatible projections.
- `reductionπ`, `powSMul_comp_reductionπ`, `reductionπIsCokernel` (module
  `Langlands.Cohomology.DivisibleSystem.Reduction`) and `powSMul` (module
  `Langlands.Cohomology.DivisibleSystem`): the reduction modulo `ℓ^r` as the cokernel of
  multiplication by `ℓ^r`.

From Mathlib: `surjective_of_mkQ_comp_surjective` (a linear map from an `I`-adically precomplete
module to an `I`-adically separated module that is surjective modulo `I` is surjective),
`Fintype.linearCombination`, `Module.Finite.of_surjective`, `Ideal.span_singleton_pow`,
`Submodule.ideal_span_singleton_smul`, `Submodule.liftQ`, `Submodule.ker_liftQ_eq_bot`,
`ShortComplex.exact_of_g_is_cokernel`, `ShortComplex.moduleCat_exact_iff`,
`ShortComplex.ShortExact.moduleCat_injective_f` and `Concrete.limit_ext`.

## Module theory for a principal ideal

`R` is a commutative ring and `a : R`.

- `Langlands.Shimura.Coefficients.mem_principalPower_smul_top`: `x ∈ (a)^n • M` if and only if `x = a^n • y` for some
  `y`; `smodEq_span_singleton_pow_iff`: `x ≡ y` modulo `(a)^n • M` if and only if
  `x - y = a^n • z` for some `z`.
- `isPrecomplete_pi`: if `M` is `(a)`-adically precomplete, so is `ι → M` for every type `ι`.
  A Cauchy sequence of `ι → M` has Cauchy coordinates; their limits form the limit, the
  differences being multiples of `a^n` coordinatewise and hence in `ι → M`. (This uses that the
  ideal is principal; the module does not treat other ideals.)
- `finite_of_finite_quotient`: if `R` is `(a)`-adically precomplete, `M` is `(a)`-adically
  separated and `M / (a) M` is finite, then `M` is a finitely generated `R`-module. With
  `Q = M / (a) M` and chosen lifts `s : Q → M`, the map `Fintype.linearCombination R s` from
  `Q → R` to `M` becomes surjective after reduction modulo `(a)` (it sends the basis vector at
  `q` to a lift of `q`); `Q → R` is precomplete by `isPrecomplete_pi`, so the map is surjective
  by `surjective_of_mkQ_comp_surjective`, and `M` is finitely generated as its image. This is the
  complete version of Nakayama's lemma in the form used by Milne.

## Limits whose projections have kernel `a^r` times the limit

`F : ℕᵒᵖ ⥤ ModuleCat R`, and `hF` says that for every `r` the kernel of the projection
`limit.π F (op r)` is `{a^r • y}`.

- `smodEq_limit_iff`: two elements of `lim F` are congruent modulo `(a)^r` if and only if their
  projections to `F r` agree.
- `isAdicComplete_limit`: `lim F` is `(a)`-adically complete. Separated: an element congruent to
  `0` modulo every `(a)^r` has zero projections, so it is `0` (`Concrete.limit_ext`).
  Precomplete: for a Cauchy sequence `f`, the projections `r ↦ limit.π F (op r) (f r)` form a
  compatible family (for `j ≤ i`, `f j ≡ f i` modulo `(a)^j`, so `f i` and `f j` have the same
  projection to `F j`); the element `limitMk F` of this family has the same projection to `F n`
  as `f n`, hence is congruent to `f n` modulo `(a)^n`.
- `finite_quotient_limit`: if moreover `F 1` is finite, then `lim F / (a) lim F` is finite: the
  projection to `F 1` vanishes on `(a) lim F` and induces an injective map
  `lim F / (a) lim F ⟶ F 1` (`Submodule.liftQ`, `Submodule.ker_liftQ_eq_bot`).

`powSMul_apply_moduleCat`: the endomorphism `powSMul ℓ r M = ℓ^r • 𝟙 M` of an `R`-module `M`
sends `x` to `(ℓ : R)^r • x`.

## Étale cohomology

- `adicCohomology_π_eq_zero_iff`: if `etaleReductionSequence X R T r q` is short exact, an
  element `x` of `H^q = (EtaleAdicCohomology.adicCohomology X R q).obj T.tower` has zero
  projection to `H^q(X, T_r)` if and only if `x = (ℓ : R)^r • y` for some `y`. The projection is
  the reduction `reductionπ` modulo `ℓ^r` followed by the first map of the sequence
  (`reductionπ_derivedAdicReductionSequence_f`), and that map is injective by short exactness;
  the reduction is the cokernel of multiplication by `ℓ^r`, whose kernel is the image of
  multiplication by `ℓ^r` (`ShortComplex.exact_of_g_is_cokernel` with `reductionπIsCokernel`).
- `etaleAdicFiniteGenerationStatement`: given `T` and the finiteness of all `H^q(X, T_m)`,
  `etaleReductionSequence_shortExact` with `mittagLefflerShortExactLimitStatement R` gives the
  short exactness of all reduction sequences. For each `q`, `adicCohomology_π_eq_zero_iff` is the
  hypothesis `hF` for the inverse system `m ↦ H^q(X, T_m)` with `a = ℓ`, so `H^q` is
  `ℓ`-adically complete by `isAdicComplete_limit`, its reduction modulo `ℓ` is finite by
  `finite_quotient_limit` (as `H^q(X, T_1)` is finite), and it is finitely generated by
  `finite_of_finite_quotient`, using that `R` is `(ℓ)`-adically complete.

Only the finiteness of `H^q(X, T_m)` in the degree `q` itself enters the completeness and
finiteness of `H^q`; the finiteness in all degrees enters the short exactness of all reduction
sequences.
