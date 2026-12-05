# Admissible pieces of the automorphic forms with a positive real central character

Let `V_χ` be the automorphic forms of the Harris similitude group on
which the positive real scalars act through a character `χ`, with the
finite-adelic action `σ` and the complexified Lie algebra action `π`.
Let `X_1, …, X_m` lie in the kernel of the real multiplier differential
`ν`. The module studies the sum of squares
`T = Σ_j π(1 ⊗ X_j)²` on `V_χ` (`cmHarrisCharacterSquareSum`) and the
kernels `ker p(T)` for complex polynomials `p`
(`cmHarrisCharacterSquareSumKernel`).

These kernels cover `V_χ` by finite-adelic subrepresentations with
finite-dimensional fixed vectors at every sufficiently small level.
This is the admissibility of the space of automorphic forms of a fixed
`K∞`-type and infinitesimal character (Borel and Jacquet, *Automorphic
forms and automorphic representations*, Corvallis 1979, part 1, §4.3(i)
and §4.7, printed pp. 195 and 197). Here it is used in the following
form.

## Results

- `cmHarrisCharacterSquareSum_finiteAction`: `σ(h)` commutes with `T`,
  because the finite-adelic action commutes with the Lie action
  (`automorphicCharacterFiniteAction_commute_lie`).
- `cmHarrisCharacterSquareSumKernel_finiteAction_mem`: hence `σ(h)`
  commutes with every `p(T)` and preserves `ker p(T)`.
- `exists_monic_aeval_cmHarrisCharacterSquareSum`: suppose the `X_j` are
  a Casimir-adapted family. That is, `X_j` lies in the Lie algebra of
  the archimedean stabilizer for `j ∈ J`, and
  `Σ_i X_i² − 2 Σ_{j ∈ J} X_j²` is central in the enveloping algebra (the
  output of `exists_harrisNormOneAdaptedCasimir`). Then every form is
  killed by `p(T)` for some monic `p`. The embedding into smooth adelic
  functions is injective and carries `T` to `smoothHarrisSquareSum`.
  The underlying smooth function of a form is `K∞`-finite and finite
  under the centre of the enveloping algebra, so
  `exists_monic_aeval_smoothHarrisSquareSum` applies.
- `finiteDimensional_cmHarrisCharacterSquareSumKernel_fixed`: let `A` be
  a division algebra, let the `X_j` span the kernel of `ν`, let `p` be
  monic and let `U` be a sufficiently small level. Then the forms in
  `ker p(T)` that are fixed by `inverseOpposite U` form a finitely
  generated complex vector space. The compact component atlas
  `cmHarrisCompactComponents` exists for a division algebra. With it,
  `finiteDimensional_cmHarrisAutomorphic_squareSumKernel` gives
  finiteness of the kernel of `p(T_U)`, where `T_U` is the same sum of
  squares on the fixed-level forms. Inclusion of fixed vectors maps
  `ker p(T_U)` onto `ker p(T) ⊓ V_χ^{inverseOpposite U}`, because it
  intertwines `T_U` with `T`.
