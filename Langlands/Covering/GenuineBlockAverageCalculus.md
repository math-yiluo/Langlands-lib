# Calculus of block unipotent averages on a cover

Module `Langlands.Covering.GenuineBlockAverageCalculus`, namespace
`Langlands.Covering.GenuineAutomorphic`.

## Setting

`K` is a number field with compact adele quotient. `p : E →* GL_r(𝔸_K)` is a cover with a lift
`s : GL_r(K) →* E` of the rational points, and `U : UnipotentLiftFamily p s` lifts, for each
`h : a + b = r`, the adelic unipotent radical `N_{(a,b)}(𝔸_K)` of the standard maximal block
parabolic subgroup of shape `(a, b)` (module `Langlands.Covering.GenuineConstantTerms`).
`blockUnipotentAverage u ψ e = ∫ ψ(u(X̃) e) dX` is the average of `ψ : E → ℂ` along a lift `u` of
the radical over the matrices with entries in `𝔸_K / K`, for the Haar probability measure
(module `Langlands.Covering.GenuineBorelConstantTerm`). Many results assume:

- `hcent`: the kernel of `p` is central; `hm`, `hker`: it has exponent dividing some `m > 0`. Then
  a homomorphic lift through `p` of a block unipotent radical is unique
  (`IsUnipotentLift.unique`).
- `hl : IsCompatibleBorelLift U ℓ`: the lifts `U.lift h` are restrictions of one homomorphic lift
  `ℓ` of the upper unitriangular group `N_r(𝔸_K)` (module `Langlands.Covering.GenuineBorelColumnLift`;
  `isCompatibleBorelLift_splitting` supplies such an `ℓ` when the kernel is central of finite
  exponent and `p` is surjective).

## Definitions

- `IsRationallyPeriodic u ψ`: `ψ (u C * g) = ψ g` for every rational matrix `C`.
- `blockEquiv`, `upperLeftBlock`, `lowerRightBlock`: the numbering `Fin a ⊕ Fin b ≃ Fin n` and the
  diagonal blocks `A` (`a × a`) and `D` (`b × b`) of an `n × n` matrix.
- `HasZeroLowerLeftBlock a g`: `g i j = 0` for `i ≥ a > j`; for invertible `g` the diagonal
  blocks are then invertible (`isUnit_det_upperLeftBlock`).
- `boxMul M N`, `boxMulEquiv`: the additive map `X ↦ M X N` of adelic `a × b` matrices in box
  coordinates, for rational `M`, `N`, and its inverse pair for invertible `M`, `N`.
- `commutationCorrection h h' X Y`: for the block unipotents `n(X)` of shape `(a, b)` and `n'(Y)`
  of shape `(a', b')`, the `(a, b)` block of `(n(X) - 1)(n'(Y) - 1)`.
- `IsBorelInvariant s f`: `f (s γ * g) = f g` for all rational upper triangular `γ`;
  `IsBorelGood s f`: `f` is continuous and Borel invariant.
- `stepAverage U k`: the average along `U.lift` of the radical of shape `(r - k, k)`;
  `stepFold U S L φ`: the step averages for the `k` in the list `L` with `S k`, applied in the
  order of `L`. `blockConstantTerm U B φ` is `stepFold U (IsCutStep B) (List.finRange r) φ`
  (`blockConstantTerm_eq_stepFold`, by `rfl`).

## Results on one average

`u` is a continuous homomorphic lift and `ψ` a continuous rationally periodic function.

- `blockUnipotentAverage_eq_box`: the average is the integral of `X ↦ ψ(u(X) e)` over the box of
  adelic fundamental domains (module `Langlands.Covering.AdeleBoxIntegrals`): reduction of the box
  measure is the Haar probability measure of the matrices over `𝔸_K / K`, and the integrand
  descends there (`constantTermIntegrand_matrixQuotientMap`).
- `continuous_blockUnipotentAverage`: the average is continuous
  (`continuous_integral_of_compactSpace` on the compact matrix quotient).
- `blockUnipotentAverage_lift_mul`: `avg(u(Y) e) = avg(e)`, by `integral_box_add`.
- `blockUnipotentAverage_eq_self_of_invariant`, `blockUnipotentAverage_conj_mul`: for `ψ`
  invariant under all of `u`, the average is `ψ`; for `β` invariant under all of `u`,
  `avg(conj ψ · β) = conj (avg ψ) · β`. Both hold for every function, since the integrand is then
  constant in `X` or has the factor `β e` constant in `X`.

## Conjugation by rational matrices

- `blockUnipotent_mul_eq_mul_blockUnipotent`: if `g` has zero lower left block with diagonal blocks
  `A`, `D`, then `n(X) g = g n(A⁻¹ X D)`.
- `lift_mul_section`: on the cover, `U.lift h X * s γ = s γ * U.lift h (A⁻¹ X D)` for rational `γ`
  with zero lower left block. Proof: `Y ↦ s γ · U.lift h (A⁻¹ Y D) · (s γ)⁻¹` is a homomorphic lift
  of the same radical by the matrix identity, so it equals `U.lift h` by uniqueness of homomorphic
  lifts of the radical (`IsUnipotentLift.unique`).
- `blockUnipotentAverage_section_mul`: if moreover `ψ (s γ * g) = ψ g`, the average has the same
  invariance. Proof: write the average as a box integral, move `s γ` across by `lift_mul_section`,
  and undo the change of variables `X ↦ A⁻¹ X D` with `integral_box_comp_addEquiv`.

## Commutation

- `blockUnipotent_apply`, `blockUnipotent_isUpperTriangular`: the entries of `n(X)`; it is upper
  unitriangular.
- `blockUnipotent_mul_blockUnipotent`: for `a ≤ a'`, `n(X) n'(Y) = n'(Y) n(X + W)` with
  `W = commutationCorrection h h' X Y`. Proof: the products `(n'(Y) - 1)(n(Z) - 1)` and
  `(n(Z) - 1)(n(X) - 1)` vanish for every `Z` (`blockUnipotent_sub_one_mul_sub_one`), and
  `(n(X) - 1)(n'(Y) - 1) = n(W) - 1` because this product is supported in the `(a, b)` block
  (`blockUnipotent_commutationCorrection`); expand both sides.
- `commutationCorrection_eq_zero`, `commutationCorrection_congr`: `W` vanishes in the columns `j`
  with `a + j < a'`, and depends only on the entries of `X` in these columns.
- `lift_mul_lift`: the same identity for `U.lift h` and `U.lift h'`, applying `ℓ` (`hl`).
- `blockUnipotentAverage_comm`: for `a ≤ a'` and `f` continuous and Borel invariant, the averages
  along the shapes `(a, b)` and `(a', b')` commute. Proof: each average of `f` is again rationally
  periodic for the other radical (`blockUnipotentAverage_section_mul` with the rational block
  unipotents, which are upper triangular). Write both iterated averages as box integrals over
  `(X, Y)`. In the inner integral over `X`, `n(X) n'(Y) = n'(Y) n(X + W(X, Y))` by
  `lift_mul_lift`, and `X ↦ X + W(X, Y)` is a shear: it translates the columns `j` with
  `a' ≤ a + j` by a continuous function of the other columns (those with `a + j < a'`), on which
  alone `W` depends (`commutationCorrection_eq_zero`, `commutationCorrection_congr`). The
  integrand `X ↦ f(n'(Y) n(X) e)` is rationally periodic in the translated columns: for a rational
  matrix `C` supported in them, `W(C, Y) = 0`, so the lift of `n(C)` commutes with `n'(Y)` by
  `lift_mul_lift`, and `f` is invariant under it. Hence `integral_box_shear` removes the shear.
  Then exchange the two integrals by Fubini's theorem (`integrable_box_prod_of_continuous`).

## Folds of step averages

`f` is Borel good (`IsBorelGood s f`).

- `IsBorelGood.stepAverage`, `IsBorelGood.stepFold`: step averages, and so folds, of Borel good
  functions are Borel good (`continuous_blockUnipotentAverage`, `blockUnipotentAverage_section_mul`).
- `stepAverage_comm`, `stepFold_stepAverage`: step averages commute on Borel good functions, so a
  step average can be moved past a fold.
- `stepFold_insert`: if `S' = S ∪ {b}` with `b ∉ S` and `L` has no duplicates, then
  `stepFold U S' L f` is `stepAverage U b (stepFold U S L f)` when `b ∈ L`, and
  `stepFold U S L f` otherwise. Proof by induction on `L`, using `stepFold_stepAverage`.
- `stepFold_lift_mul`: for `S b`, the fold over `List.finRange r` is left invariant under
  `U.lift` of the radical of step `b`: by `stepFold_insert` the average of step `b` is applied
  last, and `blockUnipotentAverage_lift_mul` applies.
- `stepFold_section_mul`: if `γ` is rational, `f (s γ * g) = f g`, and `γ` has zero lower left
  block of size `r - k` for every selected step `k`, the fold is left invariant under `s γ`
  (induction on `L` with `blockUnipotentAverage_section_mul`).
- `stepFold_congr`: the fold depends only on the selected set of steps.

## Mathematical origin

For a standard parabolic subgroup `P` with unipotent radical `N_P`, the constant term
`φ_P(g) = ∫_{N_P(K) \ N_P(𝔸_K)} φ(n g) dn` (Mœglin–Waldspurger, *Spectral decomposition and
Eisenstein series*, I.2.6) is invariant under `N_P(𝔸_K)` and under `P(K)`, and is computed by
iterated integration over the radicals of the maximal parabolic subgroups containing `P`. The
results of this module are these facts for the iterated averages that define
`blockConstantTerm`, on a cover: invariance under the lifted radicals of the cut shapes
(`stepFold_lift_mul`) and under the lifts of `P(K)` (`stepFold_section_mul`), and the independence
of the order of integration (`stepFold_insert`).
