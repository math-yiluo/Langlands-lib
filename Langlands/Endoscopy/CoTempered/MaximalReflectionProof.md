# Specializing the maximal reflection at the unitary parameter

Module `Langlands.Endoscopy.CoTempered.MaximalReflectionProof`, namespace
`Langlands.Endoscopy.CoTempered.MaximalReflection`.

## What the module proves

* `general_of_specialization (hspec : UnitaryGerm.SpecializationStatement.{max u v, max u v}) :
  MaximalReflectionGeneral.MaximalReflectionGeneralStatement.{u, v}`.
  The regularity and invertibility at `s = 0` of the normalized reflection
  `R(s) = r(s)⁻¹ J(s)` (AGIKMS, Theorem 6.5.1, Step 4, maximal case, with an arbitrary
  scalar normalizer `r`) follow from
  [the specialization statement](../UnitaryGerm.md). For each fixed input vector,
  the images under each meromorphic family must lie in a finite-dimensional subspace
  near `0` off the origin. The inverse and adjoint laws on the punctured imaginary
  axis then give mutually inverse linear equivalences by analytic extension of the
  coefficients. The proof identifies these extensions with the assigned values at
  `0` and proves that `e(0) R(0)` preserves the compact pairing.
* `maximalReflectionGeneral : MaximalReflectionGeneralStatement.{u, v}`, obtained as
  `general_of_specialization UnitaryGerm.specialization.{max u v, max u v}`. Here
  `UnitaryGerm.specialization` is the proof of the specialization statement in
  `Langlands.Endoscopy.UnitaryGermProof`.

Taking `r(s) = (x.step 1 one_ne_zero).normalizer s` for a `ClassicalMaximal` datum
`x` specializes [the general statement](MaximalReflectionGeneral.md) to
[`MaximalReflectionStatement`](MaximalReflection.md).

The proof uses, of the hypothesis `Normalized K w π μ r R S A`, only its
`Continued K R` part (meromorphy of the matrix coefficients along flat families and
the value convention at `0`). It does not use the normalizer `r`, the line structure
(`IsLine π a`, continuity and additivity of `a`), the region `A` or the Weyl-integral
formula. Hypothesis (a) gives inversion of `e(s) R(s)` and `R'(s)` on a punctured
neighbourhood of `0`. Hypothesis (b) gives adjunction for the compact pairing on
the punctured imaginary axis near `0`. The proof assumes that `e` is analytic at
`0` with `e(0) ≠ 0`. The value convention in `Continued` applies only when a finite
punctured limit exists.

## The proof

Throughout, `G = P K` (every `g` is `p k` with `p ∈ P`, `k ∈ K`), `K` is a compact
open subgroup, `ν` is a Haar measure and `b` is a positive definite hermitian form
on `V`.

1. **Restriction to `K`.** The linear map `res σ K : D.sections σ → (K → V)`,
   `f ↦ (k ↦ f(k))`, is injective (`res_injective`) because a section vanishing on `K`
   vanishes on `P K = G` by the `P`-covariance of sections. For a subgroup `H ≤ K`,
   right `H`-invariance of a section is read off from its restriction to `K`
   (`mem_fixed_iff`), so it passes between sections, for different inducing data, with
   equal restrictions to `K` (`mem_fixed_of_res`).

2. **The common model.** Let `σ` be a family of inducing representations along the
   line such that every section at every `z` extends to a flat family (a family whose
   restriction to `K` does not depend on `z`). Then the image of `res (σ z) K` is the
   same subspace `model K σ` for every `z` (`range_res`), and restriction to `K` is a
   linear equivalence `chart z : D.sections (σ z) ≃ₗ[ℂ] model K σ` (`chart`). Flat
   families have constant chart (`chart_flat`).

3. **Transported operators.** For a scalar function `c` and an operator family
   `T(s)`, the family `op c T z = chart_τ(z) ∘ (c(z) • T(z)) ∘ chart_σ(z)⁻¹` acts between
   the fixed spaces `model K σ` and `model K τ` (`op`). It is applied to `c = e`,
   `T = R` and to `c = 1`, `T = R'`.

4. **Meromorphy** (`meromorphicFamily_op`). Fix a vector of the model, the chart of
   `F(0)` for a flat family `F`. Choose an open subgroup `H` fixing `F(0)`. With
   `H' = H ∩ K`, all `F(z)` are `H'`-fixed (by step 1, since their restrictions to
   `K` agree), hence so are all `c(z) T(z) F(z)`, as `T(z)` intertwines. Their
   charts therefore lie in the image of the `H'`-fixed vectors of the induced
   representation at `0`, which is finite-dimensional by admissibility. The
   coordinates `ω ∘ ev_k` (`k ∈ K`, `ω ∈ V*`) separate this finite-dimensional
   space. Each such coordinate is a product of the analytic scalar `c(z)` and a
   matrix coefficient of `T`, meromorphic by `Continued`. The functionals along
   which a family is meromorphic form a subspace. In finite dimension, a subspace
   with zero common kernel is the whole dual (`meromorphicAt_of_separating`).
   So every coordinate is meromorphic.

5. **The inner products.** The compact pairing
   `⟨f, f'⟩ = ∫_K b(f(k), f'(k)) dν(k)` is an inner product on the sections
   (`core`). Sections are locally constant (`eventually_eval_eq`), so the integrand
   is continuous and integrable on the compact open set `K`. Hermitian symmetry,
   sesquilinearity and nonnegativity come from those of `b`. If `⟨f, f⟩ = 0`
   then `f` vanishes on `K`, since a nonzero value `f(k)` persists on an open
   neighbourhood of `k`, which has positive Haar measure (`pairing_self_eq_zero`),
   so `f = 0` by step 1. Transported along `chart(0)⁻¹`, it gives inner product
   structures on the two models. The pairing depends only on the restriction to
   `K`, so at every `z` it is the transported inner product of the charts
   (`pairing_chart`).

6. **The axis laws** (`axisLaws`). The filter `UnitaryGerm.axis` of the punctured
   imaginary line `t ↦ t i`, `t → 0`, `t ≠ 0`, is finer than `imaginaryAxis`, which is
   finer than the punctured neighbourhood filter of `0` (`axis_le_imaginaryAxis`,
   `axis_le`). Hence hypothesis (a) gives the two inversion laws and hypothesis (b),
   through `pairing_chart`, the adjunction for `op e R` and `op 1 R'`.

7. **The values at `0`.** The specialization statement now gives a linear
   equivalence `Φ` of the models with `Value (op e R) Φ` and
   `Value (op 1 R') Φ⁻¹`. Write `L` for `Φ` in the forward direction and `Φ⁻¹`
   in the reverse direction. Every coordinate of `op c T z x` extends analytically
   to `0` with value the corresponding coordinate of `L x`. Dividing the extension
   for `ω ∘ ev_k` by `c`, analytic and nonzero at `0`, gives a finite punctured
   limit for the coefficient of `T`. By `Continued` this limit equals the assigned
   coefficient at `0`. These tests separate vectors, so
   `chart_τ(0)(c(0) T(0) f) = L(chart_σ(0) f)` (`op_value_eq`).

8. **Conclusions.** Each coordinate of the restriction to `K` of
   `T(s) F(s)`, for flat `F`, agrees near `0` with the analytic extension divided by
   `c`, so it is analytic at `0` (`op_regular`), for `R` with `c = e` and for `R'`
   with `c = 1`. By step 7, `chart(0)` carries `e(0) R(0)` to `Φ` and
   `R'(0)` to `Φ⁻¹`, so `R'(0)(e(0) R(0) f) = f` and `e(0) R(0)(R'(0) g) = g`.
   By linearity `R(0)` is bijective with inverse `e(0) R'(0)`.
   To prove unitarity, fix `x`, `y`. The functions
   `z ↦ ⟨y, op e R z x⟩` and `z ↦ ⟨x, op 1 R' z y⟩` tend along the axis to
   `⟨y, Φ x⟩` and `⟨x, Φ⁻¹ y⟩`. The adjunction identifies the first with the
   conjugate of the second, so `⟨Φ x, y⟩ = ⟨x, Φ⁻¹ y⟩` (`inner_value`). With
   `y = Φ x'` and step 5 this is
   `⟨e(0) R(0) f, e(0) R(0) f'⟩ = ⟨f, f'⟩`.

## Sources

* H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local
  intertwining relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3 (AGIKMS), proof of Theorem 6.5.1, Steps 3–4, printed pp. 115–117,
  and §1.7, printed pp. 23–24, for the normalization of intertwining operators.
* J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61, 2013, Proposition 2.3.1,
  printed p. 83, and C. P. Mok, *Endoscopic classification of representations of
  quasi-split unitary groups*, arXiv:1206.0882v5, Proposition 3.3.1, printed p. 54.
  Under their induction hypotheses these propositions give multiplicativity and
  adjunction for normalized operators between parabolics with a common Levi.
  The application to the chosen lift and normalization is external to this proof,
  which takes (a) and (b) for the reflection as hypotheses.

The common models obtained by restriction to `K` can be infinite-dimensional.
Step 4 supplies the finite-dimensional subspace separately for each input vector,
as required by [the proof of the specialization theorem](../UnitaryGermProof.md).
