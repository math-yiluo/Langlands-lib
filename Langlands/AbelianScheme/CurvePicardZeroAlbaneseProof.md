# The Albanese variety of a curve is isomorphic to `Pic⁰` (proof)

Module `Langlands.AbelianScheme.CurvePicardZeroAlbaneseProof`, namespace
`Langlands.AbelianScheme`. The module proves the proposition
`CurvePicardZeroAlbaneseStatement` of the module
`Langlands.AbelianScheme.CurvePicardZeroAlbaneseStatement`:

```text
theorem curvePicardZeroAlbanese : CurvePicardZeroAlbaneseStatement.{u}
```

For a field `k`, a curve `c : C ⟶ Spec k` with `IsSmoothProperCurve c`, an
abelian scheme `J` over `Spec k` with `F : C ×_k C ⟶ J` such that
`IsAlbanese c J F`, and a commutative group scheme `P` over `Spec k` with
`IsPicardIdentityComponent c P`, the commutative group schemes
`J.toCommGroupScheme` and `P` are isomorphic.
[Statement](CurvePicardZeroAlbaneseStatement.md)

## Proof

The proof term is

```text
curvePicardZeroAlbaneseReduction curveJacobianFactorization
```

- `curvePicardZeroAlbaneseReduction` (module
  `Langlands.AbelianScheme.CurvePicardZeroAlbaneseReduction`) proves
  `CurveJacobianFactorizationStatement.{u} → CurvePicardZeroAlbaneseStatement.{u}`.
  It takes a Jacobian pair `(J', F')` from `exists_isCurveJacobianPair`. The
  hypothesis gives the existence of factorizations through `F'`, and
  `curveJacobianHomExtStatement` gives their uniqueness, so `(J', F')` is an
  Albanese pair (`IsCurveJacobianPair.isAlbanese`). Albanese pairs are unique
  up to isomorphism (`IsAlbanese.nonempty_iso`), so `J ≅ J'`. Finally
  `IsCurveJacobianPair.nonempty_iso_of_isPicardIdentityComponent` (module
  `Langlands.AbelianScheme.CurveJacobianPicardIdentityComponent`) gives
  `J'.toCommGroupScheme ≅ P`.
  [Reduction](CurvePicardZeroAlbaneseReduction.md)
  [Jacobian and identity component](CurveJacobianPicardIdentityComponent.md)
- `curveJacobianFactorization` (module
  `Langlands.AbelianScheme.CurveJacobianFactorizationProof`) proves
  `CurveJacobianFactorizationStatement.{u}`: for a Jacobian pair `(J, F)`,
  every morphism `C ×_k C ⟶ B` over `k` to an abelian scheme that vanishes on
  the diagonal is `F` followed by a homomorphism `J ⟶ B`.
  [Factorization](CurveJacobianFactorizationProof.md)

Neither ingredient distinguishes the genus, so the theorem covers curves of
genus zero as well. The theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound`
only, and has the single universe parameter `u`.

## Relation to the sources

J. S. Milne, *Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), Proposition 6.4 (PDF p. 20):
every map `φ : C × C → A` to an abelian variety with `φ(Δ) = 0` factors
uniquely as `F` followed by a homomorphism `J → A`, where
`F(P₁, P₂) = [P₁] - [P₂]`. Remark 6.5 (PDF p. 21): `(J, F)` is therefore the
Albanese variety of `C`. The two ingredients above are the existence and the
uniqueness halves of Proposition 6.4 in the form of the Library's Jacobian
pairs, and the identification of the Jacobian with the identity component of
the Picard scheme follows the definition of `Pic⁰` in Bosch, Lütkebohmert
and Raynaud, *Néron Models* (registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`), §8.4 (printed p. 233,
PDF p. 240).

The statement's page cites J. S. Milne, *Abelian varieties* (registered as
`milne-abelian-varieties-1986-author-2022`), Corollary 2.2 (PDF p. 3), to
make the isomorphism one of group schemes. The two ingredients use the
pointed case of that corollary differently:

- The comparison of Albanese pairs needs no such step. The maps
  `C ×_k C ⟶ J` are scheme morphisms, but the arrows `J ⟶ B` through which
  `IsAlbanese` factors them are homomorphisms of abelian schemes, by the
  definition of `IsAlbanese`. So `IsAlbanese.nonempty_iso` builds the
  isomorphism `J ≅ J'` from homomorphisms, and morphisms of `AbelianScheme`
  are homomorphisms of the underlying commutative group schemes.
- `curveJacobianFactorization` does use it. Its proof
  (`curveJacobianFactorizationReduction`) descends a morphism `J ⟶ B` of
  schemes that preserves the unit. The Library's pointed-rigidity theorem
  `fieldPointedMorphismRigidity` (module
  `Langlands.AbelianScheme.FieldPointedMorphismRigidityProof`) then shows
  that this morphism is a homomorphism. In this application, that is the
  assertion of Milne's Corollary 2.2 for a morphism preserving the identity.

Milne's §6 assumes positive genus; the argument here makes no case
distinction on the genus.
