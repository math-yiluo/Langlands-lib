# The long exact sequence of the vanishing-cycles triangle

The module `Langlands.Correspondence.Laumon.VanishingCyclesSequence` proves the first part of
`VanishingCyclesTriangleStatement` (of `Langlands.Correspondence.Laumon.VanishingCycles`): the
vanishing-cycles triangle `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` of a complex `K` on a strict chart
is distinguished, and the cohomology sheaves of its vertices form a long exact sequence. This is
the triangle (1.4.2.2) of SGA 7 XIII, pp. 97–98, and its long exact sequence of cohomology.

## Results

- `chosenCoconeTriangle_homologySequence_exact F u n₀ n₁ h`: for a morphism `u : X ⟶ Y` of a
  pretriangulated category `C`, a homological functor `F : C ⥤ A` to an abelian category with a
  shift sequence `F.ShiftSequence ℤ`, and integers with `n₀ + 1 = n₁`, the three short complexes
  of the long exact sequence of `F` on the chosen triangle `chosenCoconeTriangle u` are exact:
  at `F_{n₀}(Y)` (between `F_{n₀}(u)` and `F_{n₀}` of the second morphism), at `F_{n₀}(Z)`
  (between `F_{n₀}` of the second morphism and the connecting map `F.homologySequenceδ`) and at
  `F_{n₁}(X)` (between the connecting map and `F_{n₁}(u)`). Each statement holds for every proof
  `w` that the composite is zero, as in `VanishingCyclesTriangleStatement`.
- `chartVanishingTriangle_distinguished_exact Λ f K`: for a coefficient ring `Λ`, a chart `f`
  and a complex `K` on `X^nr`, `chartVanishingTriangle Λ f K` is distinguished and the three
  exactness statements hold for the cohomology functor `DerivedCategory.homologyFunctor _ 0`,
  for all `n₀ n₁` with `n₀ + 1 = n₁`. The statement is word for word the first conjunct of the
  body of `VanishingCyclesTriangleStatement`.

## Proof

`chartVanishingTriangle Λ f K` is by definition `chosenCoconeTriangle (chartSpecialization Λ f K)`,
which is distinguished by `chosenCoconeTriangle_distinguished`. For a distinguished triangle,
Mathlib's `Functor.homologySequence_exact₂`, `Functor.homologySequence_exact₃` and
`Functor.homologySequence_exact₁` give exactness at the second vertex, at the third vertex and
at the shifted first vertex, for a homological functor with a shift sequence. The cohomology
functor `DerivedCategory.homologyFunctor _ 0` is such a functor by Mathlib's instances, so the
chart case is the general lemma applied to `chartSpecialization Λ f K`.

The module opens the same local instances as `Langlands.Correspondence.Laumon.VanishingCycles`
(it removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` and gives `HasDerivedCategory.ofIsGrothendieckAbelian`
priority 20000), so that the derived categories in its statement are those of the target.
