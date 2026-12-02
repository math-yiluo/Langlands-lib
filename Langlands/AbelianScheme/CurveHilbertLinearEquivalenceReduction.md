# Constancy on linear systems from constancy on the projective line

The module `Langlands.AbelianScheme.CurveHilbertLinearEquivalenceReduction`
proves

```text
curveHilbertLinearEquivalence_of_projectiveLineAbelianConstant :
  ProjectiveLineAbelianConstantStatement.{u} → CurveHilbertLinearEquivalenceStatement.{u}
```

So if every morphism from `ℙ¹_K` to an abelian variety over a field `K` is
constant (`Langlands.AbelianScheme.ProjectiveLineAbelianConstantStatement`),
then every morphism `s : Hilb^d_{C/k} ×_k Y ⟶ B` to an abelian variety takes
the same value at linearly equivalent split divisors
(`Langlands.AbelianScheme.CurveHilbertLinearEquivalenceStatement`). The route
is the one in the Markdown page of the latter statement, after J. S. Milne,
*Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), Remark 5.6(c) and
Exercise 3.14. Linearly equivalent divisors `D ≠ D'` span a pencil
`ℙ¹_K ⟶ Hilb^d_{C/k}` through `D` and `D'`, and its composite with `s` is
constant. All declarations lie in the namespace
`Langlands.AbelianScheme.CurveHilbertPencil`.

## The class of an effective Cartier divisor

For a scheme `X` and an ideal sheaf `I` of `X`:

- `dualClass I` is the class of the dual `Iᵛ = 𝒪_X(D)` in `Pic X` when `I` is
  invertible, and `1` otherwise. `dualClass_of_isInvertible` unfolds the
  definition. `dualClass_eq_inv` says that for invertible `I` it is the
  inverse of the class of `I` (`Pic.ofIsInvertible_dual`).
- `dualClass_mul`: `𝒪(D + D') = 𝒪(D) ⊗ 𝒪(D')`, that is
  `dualClass (I * J) = dualClass I * dualClass J` for invertible `I, J`. It
  follows from the package isomorphism
  `IsInvertible.nonempty_toModules_iso_dual_tensorObj_mul`, which expresses the
  product ideal through the tensor product. `dualClass_top`: the unit ideal
  has class `1`.
- `isInvertible_prod` and `dualClass_prod`: finite products of invertible
  ideal sheaves are invertible, and `dualClass` takes them to products.

For the curve `c : C ⟶ Spec k`:

- `abelClass_eq_dualClass`: the class `abelClass c D` of a point `D` of
  `Hilb^d_{C/k}(T)` (package module `Picard.Jacobian`) is `dualClass D.1`.
- `hilbertPresheaf_map_coe`: the Hilbert functor acts on ideal sheaves by
  pullback along `baseChangeMap c f`.

## The pencil as a morphism to the Hilbert scheme

`exists_projectiveLine_hilbert`. Let `c` be smooth of relative dimension one,
proper and geometrically connected, and `T` the spectrum of a field. Let
`σ₁ σ₂ : M ⟶ L` be morphisms of invertible modules on `C_T` whose zero schemes
are distinct points `D ≠ D'` of `Hilb^d_{C/k}(T)`, and let
`e : (hilbertPresheaf c d).RepresentableBy H`. Then there is a morphism
`F : ℙ¹_T ⟶ H` of `k`-schemes whose value at `0 = [0 : 1]` is the point of `H`
corresponding to `D` and whose value at `∞` is the one corresponding to `D'`.

Proof. By `isHilbertSubscheme_pencil` of the module
`Langlands.AbelianScheme.CurveHilbertPencil`, the zero schemes of
`σ₁ + t σ₂` and of `σ₂ + t σ₁` are points `P₀` and `P_∞` of
`Hilb^d_{C/k}(𝔸¹_T)`. Through `e` they are morphisms `𝔸¹_T ⟶ H`. These agree
on `D(t)` after `t ↦ t⁻¹` (`comap_lineUnits_zeroLocus_pencilHom` and the
naturality `RepresentableBy.comp_homEquiv_symm`). So
`Langlands.AbelianScheme.exists_projectiveLine_glue` glues them to
`F : ℙ¹_T ⟶ H` with restrictions `P₀` on the affine chart and `P_∞` on the
chart at infinity. `F` lies over `k` because both restrictions do
(`Langlands.AbelianScheme.projectiveLine_hom_ext`). At `t = 0` the pencils
restrict to the zero schemes of `σ₁` and `σ₂`
(`comap_lineZero_zeroLocus_pencilHom`), that is to `D` and `D'`. The point `0`
of the affine chart is `0` of `ℙ¹_T`, and `0` of the chart at infinity is `∞`
(`ProjectiveLine.infinity`).

## Proof of the reduction

Let `D, D'` be split divisors as in the statement, with equal products of the
classes of the graphs. Here `T = Spec K` for an algebraically closed field `K`
over `k`.

1. *Linear equivalence.* `D.1` and `D'.1` are the products of the graph
   ideals, which are invertible. By `abelClass_eq_dualClass` and
   `dualClass_prod`, the hypothesis becomes `abelClass c D = abelClass c D'`.
   That is, the duals `D.1ᵛ` and `D'.1ᵛ` have the same class in `Pic(C_K)`, so
   they are isomorphic (`Pic.nonempty_iso_of_ofIsInvertible_eq`).

2. If `D.1 = D'.1`, then `D = D'` and there is nothing to prove.

3. *Sections.* The canonical section of `D.1ᵛ` is a morphism
   `σ₁ : 𝒪 ⟶ D.1ᵛ` with zero scheme `D`
   (`IsInvertible.exists_zeroLocus_eq`). The canonical section of `D'.1ᵛ`,
   composed with the isomorphism of step 1, is `σ₂ : 𝒪 ⟶ D.1ᵛ` with zero
   scheme `D'` (`IsInvertible.exists_zeroLocus_eq_of_iso`). The spectrum
   `T` of `K` is affine, integral and a single point, so
   `exists_projectiveLine_hilbert` gives `F : ℙ¹_K ⟶ H` with
   `F(0) = D` and `F(∞) = D'`.

4. *The composite with `s`.* Let `Φ = lift F (π ≫ y) ≫ s : ℙ¹_K ⟶ B` in
   `Over (Spec k)`, where `π : ℙ¹_K ⟶ Spec K` is the structure morphism. With
   `π` it defines a `K`-morphism `Φ'` from `ℙ¹_K` to the base change `B_K`
   of `B` to `K` (`AbelianScheme.baseChange`, a pullback). By the hypothesis
   `ProjectiveLineAbelianConstantStatement`, `Φ' = π ≫ z` for a `K`-point `z`
   of `B_K`. So `Φ = π ≫ z ≫ pr`, where `pr : B_K ⟶ B` is the projection.

5. *Evaluation.* For a section `p` of `π` with `p ≫ F` the point `g` of
   `H`, `lift g y ≫ s = p ≫ Φ = z ≫ pr`. Applied to `p = 0` with `g` the
   point of `D`, and to `p = ∞` with `g` the point of `D'`, this gives
   `lift (e.homEquiv.symm D) y ≫ s = lift (e.homEquiv.symm D') y ≫ s`.
