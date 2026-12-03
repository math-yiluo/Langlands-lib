# Existence of the Albanese pair of a smooth proper curve over a field

Module `Langlands.AbelianScheme.CurveAlbaneseExistenceProof`, namespace
`Langlands.AbelianScheme`.

## Declaration

`curveAlbaneseExistenceStatement : CurveAlbaneseExistenceStatement.{u}`
proves the proposition of the module
`Langlands.AbelianScheme.CurveAlbaneseExistenceStatement`: for every field `k`
and every morphism `c : C ⟶ Spec k` with `IsSmoothProperCurve c` (smooth of
relative dimension one, proper and geometrically connected), there are an
abelian scheme `J` over `Spec k` and a morphism `F : C ×_k C ⟶ J` with
`IsAlbanese c J F`. No base point on `C` is assumed, and every genus is
covered. [Statement](CurveAlbaneseExistenceStatement.md)

## Proof

The Lean term is

```text
curveAlbaneseExistence_of_curveJacobianStatements
  curveJacobianHomExtStatement curveJacobianFactorization
```

1. `curveAlbaneseExistence_of_curveJacobianStatements`
   (module `Langlands.AbelianScheme.CurveAlbaneseExistenceReduction`) derives
   `CurveAlbaneseExistenceStatement.{u}` from
   `CurveJacobianHomExtStatement.{u}` and
   `CurveJacobianFactorizationStatement.{u}`. It takes the Jacobian pair
   `(J, F)` of `c` given by `exists_isCurveJacobianPair` (module
   `Langlands.AbelianScheme.CurveJacobianPair`): `J` represents the
   degree-zero Picard functor `Pic⁰_{C/k}` compatibly with the group laws,
   and `F` classifies the family of divisor classes `[P₁] - [P₂]` given by
   the graphs of the two projections `C ×_k C ⟶ C`. The pair is the
   witness; existence of the homomorphism in the
   universal property comes from the second hypothesis and its uniqueness
   from the first. [Reduction](CurveAlbaneseExistenceReduction.md)
2. `curveJacobianHomExtStatement`
   (module `Langlands.AbelianScheme.CurveJacobianHomExtProof`) proves the
   first hypothesis: two homomorphisms `f, g : J ⟶ B` to an abelian scheme
   with `F ≫ hom f = F ≫ hom g` are equal.
   [Uniqueness](CurveJacobianHomExtProof.md)
3. `curveJacobianFactorization`
   (module `Langlands.AbelianScheme.CurveJacobianFactorizationProof`) proves
   the second hypothesis: every morphism `φ : C ×_k C ⟶ B` over `k` that
   vanishes on the diagonal is `F ≫ hom f` for a homomorphism `f : J ⟶ B`.
   [Existence](CurveJacobianFactorizationProof.md)

The theorem depends on the axioms `propext`, `Classical.choice` and
`Quot.sound` only.

## Relation to the source

The result is J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*
(Storrs, 1984), Springer 1986, author's revision of June 12, 2021
(registered as `milne-jacobian-varieties-1986-author-2021`), Proposition 6.4
(PDF p. 20) and Remark 6.5 (PDF p. 21): the Jacobian `J` of Theorem 1.1
(PDF p. 2), together with `F : C × C → J`, `(P₁, P₂) ↦ [P₁] - [P₂]`, is the
Albanese variety of `C`. Milne assumes positive genus in §6; the proof here
uses the Jacobian pair in every genus, and in genus zero the Jacobian is zero
(§2, PDF p. 6).
