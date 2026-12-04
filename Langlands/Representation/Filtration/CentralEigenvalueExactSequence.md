# Eigenvalues of a central element on the two ends of an exact sequence

Module `Langlands.Representation.Filtration.CentralEigenvalueExactSequence`, namespace
`Langlands.CentralEigenspaceSplitting`. It is a helper module of linear algebra about
representations with a filtration on whose graded pieces a central element acts by scalars. It
extends `Langlands.Representation.Filtration.CentralEigenspaceSplitting`, whose results assume
pairwise distinct scalars, to the case where only one scalar `d i` is assumed to differ from
the others.

## Setting

Let `k` be a field, `G` a monoid, `A : Rep k G` and `z : G` central
(`hz : ∀ g, z * g = g * z`). Let `s : ObjectRepFiltration A n` be a finite filtration
`0 = F_0 ≤ F_1 ≤ … ≤ F_n = A` on whose `i`-th graded piece `F_{i+1}/F_i` the element `z` acts by
the scalar `d i` (`hgr : ∀ i v, (s.gradedRepresentation i).ρ z v = d i • v`). The scalars need
not be distinct. `eigenSubrep A.ρ z hz a` is the `a`-eigenspace of `z` as a subrepresentation,
and `intervalPoly d a b = ∏_{a ≤ j < b} (X - d j)`, both from `CentralEigenspaceSplitting`.

## Declarations

Linear algebra.

- `aeval_eq_zero_of_injective`, `aeval_eq_zero_of_surjective`: a polynomial `p` with
  `p(ρ z) = 0` kills `z` on the source of an injective intertwiner into `ρ`, and on the target
  of a surjective intertwiner out of `ρ`.
- `eval_eq_zero_of_genEigenvector`: if `p(ρ z) = 0` and `v ≠ 0` has `(ρ z - a)^m v = 0`, then
  `p(a) = 0`.
- `exists_eigenvector_of_genEigenvector`: if `v ≠ 0` has `(T - a)^m v = 0` for an
  endomorphism `T`, then `T` has an eigenvector with eigenvalue `a`.

Filtrations. Fix `i` with `d j ≠ d i` for all `j ≠ i` (`hd`).

- `eval_intervalPoly_ne_zero_of_ne`: `intervalPoly d a b` does not vanish at `d i` when `i` is
  outside `[a, b)`.
- `eigenSubrep_le_of_ne`: the `d i`-eigenspace of `z` lies in `F_b` for every `b > i`.
- `eigenSubrep_inf_eq_bot_of_ne`: the `d i`-eigenspace of `z` meets `F_b` trivially for every
  `b ≤ i`.
- `eigenToGradedOfNe`: the graded projection `F_{i+1} → F_{i+1}/F_i`, restricted to the
  `d i`-eigenspace, as an intertwiner; `eigenToGradedOfNe_injective` says it is injective.
- `not_eigenvalue_sub_and_quotient`: suppose moreover that the `i`-th graded piece is
  irreducible. Let `f : A₁ → A` be an injective intertwiner and `g : A → A₂` a surjective
  intertwiner with `g ∘ f = 0`. Then `d i` is not an eigenvalue of `z` on both `A₁` and `A₂`.

## Proofs

The first two statements use that intertwiners commute with polynomials in `z`
(`intertwining_aeval`). For `eval_eq_zero_of_genEigenvector`, if `p(a) ≠ 0`, induction on `m`
shows that `(ρ z - a)^m v = 0` forces `v = 0`: for an eigenvector `w` with eigenvalue `a`,
`p(ρ z) w = p(a) w`. The generalized eigenvector statement is Mathlib's
`Module.End.hasEigenvalue_of_hasGenEigenvalue`.

`aeval_intervalPoly_mem` (from `CentralEigenspaceSplitting`) says that `intervalPoly d a b`
evaluated at `z` maps `F_b` into `F_a`. Applied to an eigenvector `v` with eigenvalue `d i`,
it multiplies `v` by the number `intervalPoly d a b (d i)`, which is nonzero when `i` is
outside `[a, b)`. For `b > i`, the interval `[b, n)` maps `v ∈ F_n = A` to a nonzero multiple
of `v` in `F_b`, so `v ∈ F_b`. For `b ≤ i` and `v ∈ F_b`, the interval `[0, b)` maps `v` to a
nonzero multiple of `v` in `F_0 = 0`, so `v = 0`.
Together, the eigenspace lies in `F_{i+1}` and meets `F_i` trivially, which is the
injectivity of `eigenToGradedOfNe`.

For `not_eigenvalue_sub_and_quotient`, let `v₁ ∈ A₁` and `v₂ ∈ A₂` be eigenvectors for
`d i`. Then `f v₁` lies in the eigenspace `E` of `A`. Choose `u` with `g u = v₂`, and let
`q = ∏_{j ≠ i} (X - d j)`. Since `(X - d i) q` kills `z` on `A` (`aeval_prod_eq_zero`),
`w = q(z) u` lies in `E`, and `g w = q(d i) v₂ ≠ 0`, so `w` is not in the image of `f`.
The image under `eigenToGradedOfNe` of `E ∩ f(A₁)` is a subrepresentation of the irreducible
`i`-th piece, and it is nonzero because it contains the image of `f v₁`. So it is the whole
piece and contains the image of `w`. By injectivity `w ∈ f(A₁)`, a contradiction.

## Provenance

The module is derived. In the proof of Renard, *Représentations des groupes réductifs
p-adiques* (French version of 9 July 2026), Théorème VII.1.3, printed pp. 224–226, the
constituents `π₁, π₂` of a reducible induced representation of length two are distinguished by
the Jacquet module of `π₁`: exactness of the Jacquet functor and irreducibility of `ρ` give
`r_P(π₁) = ρ` and `r_P(π₂) = 0` or the reverse (printed p. 225). The statement
`not_eigenvalue_sub_and_quotient` is a version of this dichotomy that needs no length count. It
locates a central eigenvalue that occurs in a single irreducible graded piece on at most one
side of a subrepresentation and its quotient. The eigenspace argument follows the Lagrange
interpolation method of `CentralEigenspaceSplitting`, and generalized eigenvalues are reduced
to eigenvalues as in Mathlib.
