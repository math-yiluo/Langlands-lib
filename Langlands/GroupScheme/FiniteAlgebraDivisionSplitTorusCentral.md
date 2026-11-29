# Split tori in the unit group of a division algebra are central

Let `k : Type u` be a field and `A` a `k`-algebra with a finite basis
`b : Module.Basis (Fin d) k A`. The group scheme `FiniteAlgebraUnits.groupScheme b` is the
unit group `GL₁(A)`. Its points over a commutative `k`-algebra `S` are `(S ⊗[k] A)ˣ`
(`FiniteAlgebraUnits.affinePointsEquiv`). This module proves that when `A` is nontrivial and
every nonzero element of `A` is a unit, every homomorphism from a split torus to `GL₁(A)` is
central. The mathematical reason is classical: a split torus acts diagonalizably on `A` by right
multiplication, and an eigenvector `y ≠ 0` is invertible because `A` is a division algebra, so
each torus point acts on `y` by right multiplication by a scalar. Hence each torus point is
a scalar.

## Results

Throughout, `i : splitTorus (Spec k) I ⟶ groupScheme b` for a finite index type `I`.

- `torusCoefficientElement_eigen_affine b I i m j S t`. This is the eigenvector identity in
  every commutative `k`-algebra `S`. Let `y = torusCoefficientElement b I i m j` and let
  `g ∈ (S ⊗[k] A)ˣ` be the unit of the torus point with unit coordinates `t : I → Sˣ`. Then
  `(1 ⊗ y) * g⁻¹ = t^m • (1 ⊗ y)`, where `t^m` is
  `splitTorus.exponentValue I t (Multiplicative.ofAdd m)`. The module
  `FiniteAlgebraRightRegularWeights` proves the case `S = k` as
  `torusCoefficientElement_eigen`. The proof is the same. The coordinates of `1 ⊗ y` in the
  base-changed basis are the image in `S` of the universal coefficient column, and
  `GeneralLinear.CocharacterDiagonal.coefficientColumn_weight` makes that column a weight
  vector over every `S`. Then `affineMatrix_rightRegular_mulVec_repr` turns the matrix action
  into right multiplication by `g⁻¹`, and the coordinate map of `(b.baseChange S)` is
  injective.
- `exists_torusCoefficientElement_ne_zero b I i`. If `A` is nontrivial, some
  `torusCoefficientElement b I i m j` is nonzero. The universal coefficient columns span
  `Fin d → k` (`GeneralLinear.CocharacterDiagonal.span_coefficientColumn`). If they were all
  zero, `Fin d → k` would be trivial, hence so would `A ≃ (Fin d → k)`.
- `commute_splitTorus_affinePoint b I i hdiv S t w`. If `A` is nontrivial and every nonzero
  element of `A` is a unit (`hdiv`), then the unit `g` above commutes with every
  `w ∈ (S ⊗[k] A)ˣ`. Take `y ≠ 0` from the previous result. Then `y` is a unit, so `1 ⊗ y` is
  a unit of `S ⊗[k] A` (image under `Algebra.TensorProduct.includeRight`). Cancelling it in the
  eigenvector identity gives `g⁻¹ = algebraMap S (S ⊗[k] A) (t^m)`, which commutes with
  everything (`Algebra.commutes`). Hence `g` also commutes with everything.
- `isCentral_of_splitTorus b I i hdiv : IsCentral i`, with the same hypotheses. Write
  `i = (torusIso R I).inv ≫ φ` with `φ = (torusIso R I).hom ≫ i`, where `R = CommRingCat.of k`
  and `torusIso` is `SplitComponent.torusIso`.
  The source of `φ` is the corepresented lattice torus of `FreeAbelianGroup I`. By
  `Corepresented.groupSchemeMap_pointsTrans`, `φ` is induced by its natural transformation of
  point functors. `Corepresented.isCentral_groupSchemeMap` reduces centrality of `φ` to the
  commutation of its values on affine points, and these are the units of the previous result.
  Precomposition preserves centrality (`IsCentral.comp`).
- `isCentral_of_isSplitTorus b hdiv j hT`. The same conclusion for a homomorphism
  `j : T ⟶ groupScheme b` from any commutative group scheme `T` that is a split torus
  (`IsSplitTorus`): compose with a splitting `T ≅ splitTorus (Spec k) J`.
- `isMaximalSplitTorus_of_isSplitComponent b hdiv hj`. With the same hypotheses on `A`, a split
  component `j` of `GL₁(A)` (`IsSplitComponent`) is a maximal split torus
  (`IsMaximalSplitTorus`). A split component is maximal among central split tori, and by the
  previous result every split subtorus of `GL₁(A)` is central.

The module assumes neither that `A` is central over `k` nor that `k` is a number field.
