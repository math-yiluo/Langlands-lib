# The Albanese variety of a curve is `Pic⁰`, granted the factorization through the Jacobian

Module `Langlands.AbelianScheme.CurvePicardZeroAlbaneseReduction`, namespace
`Langlands.AbelianScheme`.

## Statement

`CurvePicardZeroAlbaneseReductionStatement` is the proposition

```text
CurveJacobianFactorizationStatement.{u} → CurvePicardZeroAlbaneseStatement.{u}
```

The hypothesis is the proposition of
`Langlands.AbelianScheme.CurveJacobianFactorizationStatement`: for a smooth
proper geometrically connected curve `c : C ⟶ Spec k` over a field and a
Jacobian pair `(J, F)` (`IsCurveJacobianPair c J F`, module
`Langlands.AbelianScheme.CurveJacobianPair`), every `k`-morphism
`φ : C ×_k C ⟶ B` to an abelian scheme over `k` that vanishes on the diagonal
is `F` followed by a homomorphism `J ⟶ B`. The conclusion is the proposition
of `Langlands.AbelianScheme.CurvePicardZeroAlbaneseStatement`: for such a
curve, an Albanese pair `(J, F)` (`IsAlbanese c J F`) and the identity
component `P` of the Picard scheme (`IsPicardIdentityComponent c P`), the
commutative group schemes `J.toCommGroupScheme` and `P` are isomorphic.

The module proves the implication (`curvePicardZeroAlbaneseReduction`); it
does not prove the hypothesis.

## Further declarations

- `IsAlbanese.nonempty_iso hJ hJ'`: if `IsAlbanese c J F` and
  `IsAlbanese c J' F'` for the same `c : C ⟶ S`, then `J ≅ J'` as abelian
  schemes over `S`. The universal property of `(J, F)` applied to `(J', F')`
  gives `f : J ⟶ J'` with `F ≫ hom f = F'`, and symmetrically
  `g : J' ⟶ J` with `F' ≫ hom g = F`. Then `F ≫ hom (f ≫ g) = F`, as for
  `𝟙 J`, so the uniqueness in the universal property of `(J, F)` gives
  `f ≫ g = 𝟙 J`; likewise `g ≫ f = 𝟙 J'`.
- `IsCurveJacobianPair.isAlbanese c hE hJF`: for a smooth proper
  geometrically connected curve over a field, granted
  `hE : CurveJacobianFactorizationStatement`, every Jacobian pair `(J, F)`
  satisfies `IsAlbanese c J F`. The first two conditions are
  `IsCurveJacobianPair.comp_hom` and `IsCurveJacobianPair.diagonal_comp`;
  `hE` gives a factorization `f` of a morphism `φ` vanishing on the
  diagonal, and the theorem `curveJacobianHomExtStatement` (module
  `Langlands.AbelianScheme.CurveJacobianHomExtProof`) shows that every
  homomorphism `g` with `F ≫ hom g = φ` equals `f`.

## Proof of the implication

Assume `hE`. Let `k`, `c : C ⟶ Spec k` with `IsSmoothProperCurve c`, an
Albanese pair `(J, F)` and `P` with `IsPicardIdentityComponent c P` be given.
Destructuring `IsSmoothProperCurve c` puts `SmoothOfRelativeDimension 1 c`,
`IsProper c` and `GeometricallyConnected c` in context.

1. `exists_isCurveJacobianPair c` gives a Jacobian pair `(J', F')`.
2. By `IsCurveJacobianPair.isAlbanese`, `(J', F')` is an Albanese pair, so
   `IsAlbanese.nonempty_iso` gives an isomorphism `φ : J ≅ J'` of abelian
   schemes. Morphisms of abelian schemes are by definition the homomorphisms
   of the underlying commutative group schemes, so `φ` is also an
   isomorphism `J.toCommGroupScheme ≅ J'.toCommGroupScheme`.
3. `IsCurveJacobianPair.nonempty_iso_of_isPicardIdentityComponent` (module
   `Langlands.AbelianScheme.CurveJacobianPicardIdentityComponent`) gives
   `ψ : J'.toCommGroupScheme ≅ P`, and `φ` followed by `ψ` is the required
   isomorphism.

No case distinction on the genus is made: `exists_isCurveJacobianPair` gives
a Jacobian pair for every smooth proper geometrically connected curve over a
field, whatever its genus. The theorem depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only.

## Provenance

J. S. Milne, *Jacobian varieties*, registered as
`milne-jacobian-varieties-1986-author-2021`: Proposition 6.4 (PDF p. 20)
says that every map `φ : C × C → A` to an abelian variety with
`φ(Δ) = 0` factors uniquely as `F` followed by a homomorphism `J → A`, where
`F(P₁, P₂) = [P₁] - [P₂]` is defined on PDF p. 20; Remark 6.5 (PDF p. 21)
says that `(J, F)` is therefore the Albanese variety of `C` and is
characterized by this universal property. The hypothesis is the existence
half of Proposition 6.4, and `curveJacobianHomExtStatement` the uniqueness
half. Milne works in positive genus in §6; the statements used here are
stated for all genera. The identification of the Jacobian with the identity
component of the Picard scheme is described on the page of
`Langlands.AbelianScheme.CurveJacobianPicardIdentityComponent`. A morphism
of abelian varieties preserving the identity is a homomorphism (J. S. Milne,
*Abelian varieties*, Corollary 2.2); in the Library the universal property
`IsAlbanese` and the morphisms of `AbelianScheme` are already homomorphisms,
so this fact is not used.
