# Finite generation of adically separated modules

The module `Langlands.Algebra.AdicFiniteGeneration` proves the completeness form of Nakayama's
lemma: over a ring complete for an ideal `I`, if `M` is `I`-adically separated and the images of
finitely many elements of `M` generate `M / I M`, these elements generate `M`. The finiteness of
the family is needed: over `ℤ_p` with `I = (p)`, the module of null sequences is `p`-adically
separated and the coordinate vectors generate it modulo `p`, but they do not generate it. The source is Matsumura, *Commutative Ring Theory*,
Theorem 8.4, p. 58. That theorem assumes `R` complete and `M` separated. The Lean statements need only
precompleteness of `R` (`IsPrecomplete I R`: Cauchy sequences have limits, which need not be
unique) and separatedness of `M` (`IsHausdorff I M`: an element in every `I ^ n • ⊤` is zero).

## Declarations

- `Langlands.Algebra.span_eq_top_of_isHausdorff`: let `R` be a commutative ring with
  `IsPrecomplete I R`, let `M` be an `R`-module with `IsHausdorff I M`, and let `s` be a finite
  subset of `M` with `span R s ⊔ I • ⊤ = ⊤`. Then `span R s = ⊤`.
- `Langlands.Algebra.finite_of_isHausdorff`: under the same hypotheses on `R` and `M`, if the
  quotient `M ⧸ I • ⊤` is a finitely generated `R`-module, then `M` is a finitely generated
  `R`-module.
- `Langlands.Algebra.finite_of_padicInt`: let `p` be a prime, `R` a commutative ring with a ring
  homomorphism `φ : ℤ_[p] →+* R`, and `M` an `R`-module. Suppose that
  - an element `x` of `M` such that for every `n` some `y` satisfies `p ^ n • y = x` is zero, and
  - some finite subset `s` of `M` meets every class modulo `p`, that is, every `x` is `y + p • z`
    for some `y ∈ s` and `z : M`.

  Then `M` is a finitely generated `R`-module. The multiples here are natural-number multiples,
  so the hypotheses concern the additive group of `M` only.
- `Langlands.Algebra.finite_of_padicInt_of_addEquiv`: the same conclusion when the two
  hypotheses hold in an additive group `H` with an additive isomorphism `e : M ≃+ H`, written
  with integer multiples: an `x` in `H` with `x = (p : ℤ) ^ n • y` solvable for every `n` is zero,
  and some finite subset `s` of `H` meets every class modulo `p`, that is, every `x` is
  `y + (p : ℤ) • z` for some `y ∈ s` and `z : H`.
- `Langlands.Algebra.exists_finite_cover_of_ker`: let `g : H →+ G` be a homomorphism of additive
  groups with `G` finite, and `p` an integer such that every element of the kernel of `g` is
  `p • z` for some `z`. Then some finite subset of `H` meets every class modulo `p`.

## Proofs

`span_eq_top_of_isHausdorff`. Let `f : (s → R) →ₗ[R] M` be the linear combination of the
elements of `s` (`Fintype.linearCombination`); its range is `span R s`
(`Fintype.range_linearCombination`). The hypothesis `span R s ⊔ I • ⊤ = ⊤` says that `f`
followed by the quotient map `M → M ⧸ I • ⊤` is surjective. The free module `s → R` is
`I`-adically precomplete because `R` is
(`P2MW.S_IsAdicComplete_of_module_finite.M4cP1X1.isPrecomplete_pi`, from the Library's port of
the Anthropic formalization of Fermat's Last Theorem). Mathlib's
`surjective_of_mkQ_comp_surjective` then shows that `f` is surjective: a map from a precomplete
module to a separated module which is surjective modulo `I` is surjective. That lemma follows
Matsumura's successive approximation. It lifts the element to the adic completion of `s → R`
step by step and uses precompleteness to obtain an actual preimage, and separatedness of `M` to
conclude.

`finite_of_isHausdorff`. Choose finitely many generators of `M ⧸ I • ⊤` and a preimage in `M` of
each. The preimages and `I • ⊤` together span `M`: the span of the preimages and `I • ⊤` is the
inverse image under the quotient map of the image of the span of the preimages
(`Submodule.comap_map_mkQ`), and that image is the span of the chosen generators, which is
everything. The first theorem applies.

`finite_of_padicInt`. Make `M` a `ℤ_[p]`-module through `φ` (`Module.compHom`); then
`ℤ_[p] → R → M` is a scalar tower. The ring `ℤ_[p]` is complete for its maximal ideal, which is
`Ideal.span {(p : ℤ_[p])}` (`PadicInt.maximalIdeal_eq_span_p`). Membership in
`(Ideal.span {p}) ^ n • ⊤` means being `p ^ n • y` for some `y`
(`Ideal.span_singleton_pow`, `Submodule.ideal_span_singleton_smul`,
`Submodule.mem_smul_pointwise_iff_exists`, and `Nat.cast_smul_eq_nsmul` to pass between the
scalar `(p : ℤ_[p]) ^ n` and the natural-number multiple). So the first hypothesis is
`IsHausdorff (Ideal.span {p}) M`, and the second gives `span ℤ_[p] s ⊔ (Ideal.span {p}) • ⊤ = ⊤`.
By the first theorem `s` spans `M` over `ℤ_[p]`. Hence `M` is finitely generated over `ℤ_[p]`
and therefore over `R` (`Module.Finite.of_restrictScalars_finite`).

`finite_of_padicInt_of_addEquiv`. The hypotheses of `finite_of_padicInt` are checked in `M`
through `e`. For the first, if `x` in `M` has `p ^ n • y_n = x` for every `n`, then
`e x = (p : ℤ) ^ n • e y_n` (`map_nsmul`, `natCast_zsmul`), so `e x = 0` and `x = 0`. For the
second, the image `e.symm '' s` is finite, and `x = e.symm y + p • e.symm z` whenever
`e x = y + (p : ℤ) • z`.

`exists_finite_cover_of_ker`. The image of `g` is finite; choose a preimage `f w` of each element
`w` of the image. The range of `f` is finite. For `x` in `H`, the difference `x - f (g x)` lies in
the kernel of `g`, so it is `p • z` for some `z`, and `x = f (g x) + p • z`.
