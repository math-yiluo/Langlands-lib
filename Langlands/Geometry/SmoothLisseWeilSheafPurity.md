# Purity for lisse Weil sheaves on smooth proper schemes of arbitrary dimension

The module `Langlands.Geometry.SmoothLisseWeilSheafPurity` proves
`Langlands.Geometry.EtaleSmoothProperPurity.SmoothLisseWeilSheafPurityStatement` (module
`Langlands.Geometry.EtaleSmoothProperPurityInputs`) by the theorem
`Langlands.Geometry.EtaleSmoothProperPurity.smoothLisseWeilSheafPurity`.

## The statement

Let `k₀` be a finite field, `ℓ` a prime different from the characteristic of `k₀`, and `X` a
scheme over `Spec k₀` whose structure morphism is proper and smooth. Let `F` be a lisse Weil sheaf
on `X` (`WeilSheaf k₀ ℓ X`) that is punctually `ι`-pure of weight `w` for an embedding
`ι : ℚ̄_ℓ → ℂ` (`PadicAlgCl ℓ →+* ℂ`). Then for every `i : ℤ` the Frobenius module
`Hⁱ(X ⊗ k̄, F)` (`F.cohomology i`) is `ι`-pure of weight `w + i` over `k₀`: every eigenvalue `α`
of its Frobenius has `‖ι α‖ = q^((w + i)/2)`, where `q` is the number of elements of `k₀`.

The weil-conjectures package proves this when `X` is smooth of pure relative dimension `d`
(`AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse`, blueprint
`theorem-purity-higher-direct-images-under`). The statement here drops that hypothesis. The
reduction is standard: the relative dimension of a smooth morphism is locally constant, so a
smooth scheme over a field is the disjoint union of open and closed pieces of pure relative
dimension, and the cohomology of a disjoint union is built from that of the pieces.

## The proof

All declarations except the last are in the namespace
`Langlands.Geometry.SmoothLisseWeilSheafPurity`. Throughout, `g : X ⟶ Spec k` is a morphism to
the spectrum of a field.

**Loci of fixed relative dimension.**

- `dimLocus g n`: the union of the opens `V` of `X` such that `V ⟶ X ⟶ Spec k` is smooth of
  relative dimension `n`. `mem_dimLocus` describes its points.
- `smoothOfRelativeDimension_of_le`: smoothness of relative dimension `n` passes from an open to a
  smaller open, since the inclusion is an open immersion (smooth of relative dimension `0`).
- `eq_of_mem_dimLocus`: a point lies in the loci of at most one relative dimension. On the
  intersection of two opens witnessing relative dimensions `m` and `n`, the morphism to `Spec k`
  is smooth of both relative dimensions, so `m = n` by the package lemma
  `SmoothOfRelativeDimension.eq_of_field`.
- `exists_mem_dimLocus`: if `g` is smooth, every point lies in some locus, by the local structure
  of smooth morphisms (`Smooth.exists_smoothOfRelativeDimension_resLE`, package).
- `smoothOfRelativeDimension_dimLocus`: `g` restricted to `dimLocus g n` is smooth of relative
  dimension `n`, since this holds locally on the source
  (`smoothOfRelativeDimension_of_forall_exists_mem`, package).
- `isClosed_dimLocus`: for `g` smooth, `dimLocus g n` is closed. Its complement is the union of
  the loci of the other relative dimensions, which are open.
- `exists_dimLocus_eq_bot`: for `g` smooth and `X` quasi-compact, there is `m` with
  `dimLocus g n` empty for all `n > m`. The loci cover `X`, so finitely many of them do.
- `smoothOfRelativeDimension_of_forall_mem`: if every point lies in `dimLocus g n`, then `g` is
  smooth of relative dimension `n`.
- `mem_dimLocus_of_comp`: for an open immersion `f : Z ⟶ X`, a point `z` of
  `dimLocus (f ≫ g) n` maps into `dimLocus g n`. An open `V` of `Z` around `z` maps isomorphically
  onto the open `f(V)` of `X` (`Scheme.Hom.isoImage`).

**The open–closed step.**
`isPureOfWeightOver_compactlySupportedCohomology_of_openClosed`: let `X` be separated, of finite
type and quasi-compact over `k₀`, let `j : U ⟶ X` be a quasi-compact open immersion and
`i : Z ⟶ X` a closed immersion with complementary images, all over `k₀`, and let `G` be a Weil
sheaf on `X`. If `H_c^r(U ⊗ k̄, j^*G)` and `H_c^r(Z ⊗ k̄, i^*G)` are `ι`-pure of weight `w`, so is
`H_c^r(X ⊗ k̄, G)`. The package's distinguished triangle
`Ra_! j_! j^*G ⟶ Ra_! G ⟶ Ra_! i_* i^*G ⟶`
(`WeilComplex.exists_distTriang_derivedLowerShriek_openClosed`), with the identifications of its
outer terms copied from the package proof of
`WeilSheaf.subsingleton_compactlySupportedCohomology_of_openClosed`, gives an exact sequence
`H_c^r(U, j^*G) ⟶ H_c^r(X, G) ⟶ H_c^r(Z, i^*G)` of Frobenius modules
(`WeilComplex.exact_cohomologyMap`). An eigenvalue of the Frobenius in the middle term is one in an
outer term (`FrobeniusModule.hasEigenvalue_of_exact`).

**The induction.** `isPureOfWeightOver_cohomology_of_dimLocus_eq_bot ι w m` states the conclusion
for every smooth proper `k₀`-scheme `X` with `dimLocus (X ⟶ Spec k₀) n` empty for all `n > m`, by
induction on `m`.

- For `m = 0`, every point of `X` lies in `dimLocus g 0`, so `X` is smooth of relative dimension
  `0` and the package theorem applies.
- For `m + 1`, let `U = dimLocus g (m + 1)` and `Z` the open subscheme on its complement. Both are
  open and closed in `X`, so their inclusions are open and closed immersions, and `U` and `Z` are
  proper over `k₀`. `U` is smooth of relative dimension `m + 1`, and the restrictions of `F` to
  `U` and `Z` are lisse (`WeilSheaf.IsLisse.upperStar`) and punctually pure of weight `w`
  (`WeilSheaf.IsPunctuallyPureOfWeight.upperStar`). The package theorem gives purity of
  `Hʳ(U ⊗ k̄, F|_U)`. Every point of `dimLocus (Z ⟶ Spec k₀) n` with `n > m` maps into
  `dimLocus g n` (`mem_dimLocus_of_comp`), which is empty for `n > m + 1` and equal to `U`, disjoint
  from `Z`, for `n = m + 1`. So the induction hypothesis gives purity of `Hʳ(Z ⊗ k̄, F|_Z)`. For
  proper schemes compactly supported cohomology is isomorphic to ordinary cohomology as a Frobenius
  module (`WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology`). The open–closed step
  then gives purity of `H_c^r(X ⊗ k̄, F)`, hence of `Hʳ(X ⊗ k̄, F)`.

**The statement.** `smoothLisseWeilSheafPurity`: `X` is quasi-compact, being quasi-compact over
the quasi-compact `Spec k₀`. So `exists_dimLocus_eq_bot` provides `m`, and the induction applies.
