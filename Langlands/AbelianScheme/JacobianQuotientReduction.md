# Abelian varieties as quotients of Jacobians from three curve statements

Module `Langlands.AbelianScheme.JacobianQuotientReduction`, namespace
`Langlands.AbelianScheme`.

## Declaration

`jacobianQuotient_of_curveStatements hJ hC hG` is the implication

```text
CurveAlbaneseExistenceStatement.{u} →
  ConnectedMultiplicationPreimageCurveStatement.{u} →
    ConnectedMultiplicationPreimageGenerationStatement.{u} →
      JacobianQuotientStatement.{u}
```

The three hypotheses are the propositions of the modules
`Langlands.AbelianScheme.CurveAlbaneseExistenceStatement` (every smooth
proper geometrically connected curve over a field has an Albanese pair),
`Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveStatement`
(every abelian variety over an infinite field receives a smooth proper curve
whose preimages under multiplication by integers prime to the characteristic
are geometrically connected) and
`Langlands.AbelianScheme.ConnectedMultiplicationPreimageGenerationStatement`
(such a curve generates: every homomorphism through which its difference
map factors is surjective). The conclusion is the proposition of
`Langlands.AbelianScheme.JacobianQuotientStatement`. The module proves the
implication only; it proves none of the four propositions.

## Proof

Let `k` be an infinite field and `A` an abelian scheme over `Spec k`.

1. `hC k A` gives a scheme `C`, a morphism `c : C ⟶ Spec k` with
   `IsSmoothProperCurve c`, a morphism `i : C ⟶ A.X.left` with
   `hi : i ≫ A.X.hom = c`, and the geometric connectedness of the preimages
   `[n]⁻¹(C)` for all `n` with `(n : k) ≠ 0`.
2. `hJ k C c` applied to `IsSmoothProperCurve c` gives an abelian scheme `J`
   over `Spec k` and `F : pullback c c ⟶ J.X.left` with `IsAlbanese c J F`.
3. The difference map `curveDifference A c i hi : C ×_k C ⟶ A` (module
   `Langlands.AbelianScheme.CurveDifference`) is a morphism over `Spec k`
   (`curveDifference_comp_hom`) vanishing on the diagonal
   (`diagonal_comp_curveDifference`). The universal property in
   `IsAlbanese c J F`, applied to `B = A` and this map, gives a homomorphism
   `f : J ⟶ A` with `F ≫ hom f = curveDifference A c i hi`.
4. `hG` applied to `k`, `A`, `C`, `c`, `i`, `hi`, `IsSmoothProperCurve c`,
   the connectedness from step 1, `B = J`, `f` and `ψ = F` gives that
   `hom f` is surjective.

The curve `C`, its structure morphism `c`, the pair `(J, F)` and `f` are the
witnesses of `JacobianQuotientStatement`, with `IsSmoothProperCurve c` from
step 1, `IsAlbanese c J F` from step 2 and `Surjective (hom f)` from step 4.

## Provenance

The reduction follows the proof of Theorem 10.1 in J. S. Milne, *Jacobian
varieties*, in *Arithmetic Geometry* (Storrs, 1984), Springer 1986, author's
revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), PDF pp. 34–35: a curve on `A`
is constructed with Bertini's theorem, the homomorphism from its Jacobian to
`A` is the one given by the Albanese property (Proposition 6.4) applied to
the difference map of the curve, and the connectedness of preimages shows
that this homomorphism is surjective. Each of the three hypotheses is one of
these steps; their Markdown pages describe how they correspond to the
source.
