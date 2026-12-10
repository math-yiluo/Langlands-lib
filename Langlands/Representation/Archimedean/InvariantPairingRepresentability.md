# Invariant pairings into admissible modules are represented by intertwiners

Module `Langlands.Representation.Archimedean.InvariantPairingRepresentability`, namespace
`Langlands.Archimedean.InvariantPairing`.

Let `K` be a topological group, `ρ₁` a representation of `K` on a complex vector space `V`
whose vectors are `K`-finite with continuous matrix coefficients, and `ρ₂` a representation
of `K` on `E` that is admissible (`IsAdmissibleGKModule`: each `K`-type occurs with finite
multiplicity) and whose vectors are `K`-finite. The module shows that a `K`-invariant pairing
between `V` and `E` is given by a `K`-equivariant linear map, and it derives Schur's lemma for
invariant forms on irreducible admissible `(𝔤, K)`-modules.

## Results

- `exists_mem_forall_inner_eq`, `eq_of_mem_of_forall_inner_eq`. On a finite-dimensional
  subspace `W` of an inner product space, a conjugate-linear form is `u ↦ ⟪u, s⟫` for some
  `s ∈ W`, and an element of `W` is determined by its inner products with `W`.
- `exists_intertwiner_of_invariant_pairing`. Let `ρ₂` act unitarily on the inner product
  space `E`. Every pairing `B : V → E → ℂ`, linear in the first variable, conjugate linear in
  the second and invariant (`B(ρ₁(k) y, ρ₂(k) u) = B(y, u)`), is `B(y, u) = ⟪u, S y⟫` for a
  linear `S : V → E` with `S ρ₁(k) = ρ₂(k) S`.
- `intertwines_lie_of_inner_eq`. If moreover `B(π₁(X) y, u) + B(y, π₂(X) u) = 0` and `π₂(X)`
  is skew for the inner product, then `S π₁(X) = π₂(X) S`.
- `exists_intertwiner_of_invariantPositiveForm`, `intertwines_lie_of_form_eq`. The same two
  statements with a `K`-invariant positive definite Hermitian form `b`
  (`InvariantPositiveForm`) on `F` in place of an inner product space structure.
- `form_add_right`, `form_smul_right`, `form_self_eq_ofReal`, `form_self_re_pos`. Complex
  linearity of such a form in the second variable (it is conjugate-linear in the first
  variable), reality of `b(u, u)`, and positivity of
  its real part for `u ≠ 0`.
- `exists_pos_form_eq_of_intertwiner` (**Schur's lemma for invariant forms**). Let
  `(ρ₁, π₁)` be an irreducible admissible `(𝔤, K)`-module with `K`-finite vectors and
  continuous matrix coefficients, with an invariant positive form `b₁`, and let `b₂` be an
  invariant positive form on a `(𝔤, K)`-module `(ρ₂, π₂)`. Suppose `b₁` and `b₂` are skew
  under `π₁(X)` and `π₂(X)` for all `X` in a set `s` spanning the Lie algebra. Then every
  injective linear map `S` that intertwines the `K`-actions and the actions of the elements
  of `s` satisfies `b₂(S y, S y') = c b₁(y, y')` for some real `c > 0`.
- `intertwines_of_span_eq_top`. A linear map intertwining `π₁` and `π₂` on a spanning set
  intertwines them on the whole Lie algebra.
- `injective_of_isIrreducibleGKModule`, `surjective_of_isIrreducibleGKModule`. A nonzero
  `(𝔤, K)`-intertwiner out of an irreducible module is injective, and one into an
  irreducible module is surjective (kernel and image are submodules).

## Proofs

For `exists_intertwiner_of_invariant_pairing`, fix `y ∈ V`. Its `K`-orbit spans a
finite-dimensional subspace `F_y`, on which `K` acts by a continuous matrix representation
`τ` (`GKModuleDensity.continuous_matrixRep`). By admissibility the space of `K`-intertwiners
from `τ` to `E` (`gkIntertwiners`) is finite dimensional, so the images of all of them span
a finite-dimensional subspace `E₀` of `E`. The pairing `B(y, ·)` vanishes on the orthogonal
complement of `E₀`: for `u` there, the `K`-orbit of `u` spans a finite-dimensional subspace
`U`; the representative `w(z) ∈ U` of `B(z, ·)` on `U` depends linearly and `K`-equivariantly
on `z` (unitarity of `ρ₂` and invariance of `B`), so `w` restricted to `F_y` is one of the
intertwiners and `w(y) ∈ E₀`, while `u ⊥ E₀` gives `B(y, u) = ⟪u, w(y)⟫ = 0`. Hence the
representative `s ∈ E₀` of `B(y, ·)` on `E₀` represents it on all of `E`, and `S y = s` is
well defined by `eq_of_mem_of_forall_inner_eq`. Linearity and equivariance of `S` follow from
uniqueness of representatives (`ext_inner_left`).

`intertwines_lie_of_inner_eq` is the identity
`⟪u, S π₁(X) y⟫ = B(π₁(X) y, u) = -B(y, π₂(X) u) = -⟪π₂(X) u, S y⟫ = ⟪u, π₂(X) S y⟫`.
The form versions equip `F` with the inner product space structure of `b`
(`InvariantPositiveForm.toInnerProductCore`) and apply the inner product versions.

For `exists_pos_form_eq_of_intertwiner`, `B(y, u) = b₂(S u, S y)` is a `K`-invariant
pairing of `V` with itself; representing it against `b₁` gives a `K`-equivariant `T` with
`b₂(S u, S y) = b₁(u, T y)`. The skewness of both forms and the intertwining property of `S`
show that `T` commutes with `π₁(X)` for `X ∈ s`, hence with all of `π₁` by
`Submodule.span_induction`. Schur's lemma for irreducible admissible `(𝔤, K)`-modules
(`IsIrreducibleGKModule.exists_eq_algebraMap_of_commute`, module `AdmissibleGKSchur`) makes
`T` a scalar `c`. Comparing `b₂(S y, S y)` and `b₁(y, y)` at a nonzero `y`, both positive,
shows that `c` is real and positive.

## Sources

The representability and Schur arguments are standard for admissible `(𝔤, K)`-modules. Their
use in the Library is the one of N. R. Wallach, *Real Reductive Groups I* (1988),
Theorem 3.4.11, printed pp. 85–86: irreducible unitary representations are unitarily
equivalent if and only if they are infinitesimally equivalent. The proofs here are written
for the definitions of the Library and do not follow a particular text.
