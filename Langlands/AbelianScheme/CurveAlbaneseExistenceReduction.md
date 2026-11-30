# The Albanese pair of a curve from the universal property of its Jacobian

Module `Langlands.AbelianScheme.CurveAlbaneseExistenceReduction`, namespace
`Langlands.AbelianScheme`.

## Declaration

`curveAlbaneseExistence_of_curveJacobianStatements hU hE` is the implication

```text
CurveJacobianHomExtStatement.{u} →
  CurveJacobianFactorizationStatement.{u} →
    CurveAlbaneseExistenceStatement.{u}
```

The two hypotheses are the propositions of the modules
`Langlands.AbelianScheme.CurveJacobianHomExtStatement` (two homomorphisms out
of the Jacobian `J` of a curve that agree after composing with
`F : C ×_k C ⟶ J`, `(P₁, P₂) ↦ [P₁] - [P₂]`, are equal) and
`Langlands.AbelianScheme.CurveJacobianFactorizationStatement` (every
`k`-morphism `C ×_k C ⟶ B` to an abelian variety vanishing on the diagonal
factors as `F` followed by a homomorphism `J ⟶ B`). Both are stated for a
Jacobian pair `(J, F)` in the sense of `IsCurveJacobianPair` (module
`Langlands.AbelianScheme.CurveJacobianPair`). The conclusion is the
proposition of `Langlands.AbelianScheme.CurveAlbaneseExistenceStatement`. The
module proves the implication only; it proves neither hypothesis.

## Proof

Let `k` be a field, `C` a scheme and `c : C ⟶ Spec k` a morphism with
`IsSmoothProperCurve c`. Destructuring this hypothesis puts the instances
`SmoothOfRelativeDimension 1 c`, `IsProper c` and `GeometricallyConnected c`
in context.

1. `exists_isCurveJacobianPair c` gives an abelian scheme `J` over `Spec k`
   and `F : pullback c c ⟶ J.X.left` with `IsCurveJacobianPair c J F`. This
   theorem is proved in `Langlands.AbelianScheme.CurveJacobianPair` from the
   existence of the Jacobian in the `weil-conjectures` package
   (`AlgebraicGeometry.exists_jacobian_of_geometricallyConnected`).
2. `IsCurveJacobianPair.comp_hom` gives `F ≫ J.X.hom = pullback.fst c c ≫ c`
   and `IsCurveJacobianPair.diagonal_comp` gives
   `pullback.diagonal c ≫ F = c ≫ η[J.X].left`: the first two conditions of
   `IsAlbanese c J F`.
3. For the universal property, let `B` be an abelian scheme over `Spec k` and
   `φ : pullback c c ⟶ B.X.left` a morphism over `k` vanishing on the
   diagonal. `hE` applied to `(J, F)`, `B` and `φ` gives a homomorphism
   `f : J ⟶ B` with `F ≫ hom f = φ`.
4. If `g : J ⟶ B` also satisfies `F ≫ hom g = φ`, then
   `F ≫ hom g = F ≫ hom f`, and `hU` applied to `(J, F)`, `B`, `g` and `f`
   gives `g = f`. So `f` is unique.

The pair `(J, F)` is the witness of `CurveAlbaneseExistenceStatement`. The
theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound`
only.

## Provenance

The reduction follows J. S. Milne, *Jacobian varieties*, in *Arithmetic
Geometry* (Storrs, 1984), Springer 1986, author's revision of June 12, 2021
(registered as `milne-jacobian-varieties-1986-author-2021`). Theorem 1.1
(PDF p. 2) gives the Jacobian `J`, §6 (PDF p. 20) defines
`F : C × C → J` and notes that it is defined over `k` and zero on the
diagonal, and Proposition 6.4 (PDF p. 20) with Remark 6.5 (PDF p. 21) says
that `(J, F)` has the universal property of the Albanese pair. The two
hypotheses are the existence and the uniqueness half of Proposition 6.4;
their Markdown pages describe how they correspond to the source. Milne
assumes positive genus in §6; the two hypotheses are stated for all genera,
and for genus zero the Jacobian is zero (§2, PDF p. 6).
