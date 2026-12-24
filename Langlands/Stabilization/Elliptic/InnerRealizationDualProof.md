# Inner classes of realizing isomorphisms: proof

The module `Langlands.Stabilization.Elliptic.InnerRealizationDualProof` proves
`Langlands.Stabilization.Elliptic.innerRealizationDual : InnerRealizationDualStatement`.

## The statement

`H` and `H'` are quasi-split groups over a number field `F`, and `K = AlgebraicClosure F`. They
have dual models `M` and `M'` in matrix L-groups whose dual groups are `D, D' ≤ GL_n(ℂ)`. The
matrices `x` and `x'` conjugate `D` onto `D'`. `e, e' : H ≅ H'` realize `x` and `x'` on maximal
tori (`TorusRealization`). Then `e'_K = e_K ≫ Int(h)` for some rational point `h` of `H'_K`
exactly when, for some `h ∈ D'`, conjugation by `x' x⁻¹` agrees on `D'` with conjugation by `h`:
`x' x⁻¹ u (x' x⁻¹)⁻¹ = h u h⁻¹` for all `u ∈ D'`.

## Auxiliary results

Pullback of complex dual tori is contravariantly functorial. The proof uses
`dualPullback_comp` and `dualPullback_id` from [RegularTransferUnique](RegularTransferUnique.md).

- `isSplitTorus_baseChange_algebraicClosure`: over a field of characteristic zero, a torus splits
  over `AlgebraicClosure F`. The proof takes a finite splitting field
  (`torusFiniteGaloisSplitting`), embeds it into `AlgebraicClosure F`, and applies
  `IsSplitTorus.baseChange_fieldTower`.
- `isConnected_range_of_diagonal`: let `Λ ≃ ℤ^I` with `I` finite. Let
  `j : Hom(Λ, ℂˣ) → GL_n(ℂ)` be a homomorphism, `p ∈ GL_n(ℂ)` and `w_k ∈ Λ` with
  `p j(z) p⁻¹ = diag(z(w_k))` for all `z`. Then the range of `j` is connected. For `s ∈ ℂ^I`, let
  `Φ(s)` be the character `λ ↦ exp(Σ_i λ_i s_i)`. Every character is some `Φ(s)`: take
  `s_i = log z(e_i)` and compare the two homomorphisms on the basis vectors (`functions_ext'`,
  `ext_int`). So the range of `j` is the image of `s ↦ j(Φ(s))`. This map is continuous in `GL_n(ℂ)`
  (`Units.continuous_iff`): its matrix is `p⁻¹ diag(exp(Σ_i (w_k)_i s_i)) p`, and its inverse is
  `j(Φ(-s))`. Hence the range is the continuous image of the connected space `ℂ^I`.
- `innerRealizationDual_iff`: the statement, with its data as explicit hypotheses.
  `innerRealizationDual` applies it.

## Common setup

Fix a choice `b` of maximal torus and derived cover of `H` (`nonempty_choice`). Applying `e`'s
realization to `b` gives a choice `d` of `H'`, an isomorphism `f : T_b ≅ T_d` with
`b.inclusion ≫ e = f ≫ d.inclusion`, and `y ∈ D'` with
`y x j_b(f^* z) x⁻¹ y⁻¹ = j'_d(z)`. Here `j_b = M.embed b`, `j'_d = M'.embed d` and
`f^* = dualPullback b d (f_K)`. Applying `e'`'s realization gives `d'`, `f'` and `y'` in the
same way. Put `φ = f_K⁻¹ ≫ f'_K : T_{d,K} ≅ T_{d',K}`. Then:

- (`hrel`) `j'_d(φ^* z') = y x j_b(f'^* z') x⁻¹ y⁻¹`, from `dualPullback_comp` and
  `f_K ≫ φ = f'_K`;
- (`hsurj`) `f'^*` is surjective, with right inverse `(f'⁻¹)^*`;
- (`key`) `d.inclusion_K ≫ e_K⁻¹ ≫ e'_K = φ ≫ d'.inclusion_K`. This comes from the two
  relations between `b.inclusion`, `e`, `e'`, `f` and `f'` over `F`, after base change.

## Forward direction

Suppose `e'_K = e_K ≫ Int(h)`. Then `Int(h) = e_K⁻¹ ≫ e'_K`, so by `key` the pair `(h, φ)` is a
conjugation comparison from `d` to `d'` (`Choice.IsConjugationComparison`). The comparison axiom
`M'.compare` gives `w ∈ D'` with `w j'_{d'}(z') w⁻¹ = j'_d(φ^* z')`. Put `k = y⁻¹ w y' ∈ D'` and
`g₁ = x⁻¹ k x'`. Combining with `hrel`, the realization identity for `y'` and `hsurj`, `g₁` commutes
with every element of `S = range j_b`. Also, `g₁` normalizes `D`, because `x` and `x'` conjugate
`D` onto `D'` and `k ∈ D'`.

The dual-side theorem `Langlands.Group.matrixTorusFixingInner` applies to `D` and `S`:

- `D` is polynomially defined (`Endoscopy.Data.isPolynomiallyDefined_dual`), connected (the
  connectedness field of the L-group) and has no nontrivial normal unipotent subgroup
  (`DualModel.reductive`);
- `S ≤ D`, `S` is simultaneously diagonalizable and `D ⊓ centralizer S = S`, by
  `IsDualEmbedding` for `j_b`;
- `S` is connected, by `isConnected_range_of_diagonal`. The cocharacter lattice of `T_{b,K}` is
  `ℤ^I` (`IsSplitTorus.exists_cocharacterCoordinates` with
  `isSplitTorus_baseChange_algebraicClosure`).

It gives `t ∈ S` with `g₁ u g₁⁻¹ = t u t⁻¹` for all `u ∈ D`. Put `h' = x' t x'⁻¹ k⁻¹`. It lies in
`D'`, since `t ∈ D`. Let `u ∈ D'` and `u₁ = x'⁻¹ k⁻¹ u k x' ∈ D`. Then
`x' x⁻¹ u (x' x⁻¹)⁻¹ = x' g₁ u₁ g₁⁻¹ x'⁻¹ = x' t u₁ t⁻¹ x'⁻¹ = h' u h'⁻¹`.

## Converse direction

Suppose `h' ∈ D'` and `x' x⁻¹ u (x' x⁻¹)⁻¹ = h' u h'⁻¹` for all `u ∈ D'`. Let `v` be an element
of `S`. Then `x v x⁻¹ ∈ D'`, so `x' v x'⁻¹ = h' (x v x⁻¹) h'⁻¹`. With `hrel` and the realization
identity for `y'`, `w = y h'⁻¹ y'⁻¹ ∈ D'` satisfies `w j'_{d'}(z') w⁻¹ = j'_d(φ^* z')` for all
`z'`. The converse half of `M'.compare` gives a rational point `g` with
`d.inclusion_K ≫ Int(g) = φ ≫ d'.inclusion_K`. Put `ψ = e_K⁻¹ ≫ e'_K ≫ Int(g)⁻¹`, an
automorphism of `H'_K`. By `key`, `ψ` is the identity on the maximal torus `d.inclusion_K`. The
group-side theorem `GroupScheme.exists_innerIso_of_comp_baseChange_eq` gives `m` with
`Int(m) = ψ`. Then `Int(g m) = Int(m) ≫ Int(g) = e_K⁻¹ ≫ e'_K` (`innerIso_mul_hom`), so
`e'_K = e_K ≫ Int(g m)`.
