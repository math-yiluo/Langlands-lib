# Weil restriction of an abelian scheme along a finite separable field extension

`Langlands.AbelianScheme.FiniteSeparableWeilRestrictionStatement` says that
the Weil restriction `Res_{L'/L} B'` of an abelian scheme `B'` over `Spec L'`,
for a finite separable field extension `L → L'`, exists and is an abelian
scheme over `Spec L`. The module states the proposition and does not prove
it.

## Statement

The universe is `u`. The data are fields `L` and `L'` with an `L`-algebra
structure on `L'` and the hypotheses `Module.Finite L L'` and
`Algebra.IsSeparable L L'`, so `L → L'` is a finite separable field
extension. Write `g = Spec.algebraMap L L' : Spec L' ⟶ Spec L`. For every
abelian scheme `B'` over `Spec L'` (the bundle `AbelianScheme` of
`Langlands/AbelianScheme/Basic.lean`: a commutative group object of
`Over (Spec L')` whose structure morphism is smooth, proper and
geometrically connected), the conclusion is that there are

- an abelian scheme `R` over `Spec L`, and
- a homomorphism of abelian schemes `ε : (baseChange g).obj R ⟶ B'` over
  `Spec L'`, where `(baseChange g).obj R` is the base change
  `R ×_L L'` with its induced group structure (its underlying object of
  `Over (Spec L')` is `(Over.pullback g).obj R.X`, the scheme
  `pullback R.X.hom g`),

such that for every object `T` of `Over (Spec L)` the map

```text
(T ⟶ R.X)  →  ((Over.pullback g).obj T ⟶ B'.X)
p          ↦  (Over.pullback g).map p ≫ (groupHom ε).hom.hom
```

is bijective. Here `T ⟶ R.X` is the set of `L`-morphisms from `T` to the
underlying scheme of `R`, `(Over.pullback g).map p : T ×_L L' ⟶ R ×_L L'`
is the base change of `p`, and `(groupHom ε).hom.hom` is the morphism of
`Over (Spec L')` underlying `ε`. So `(R, ε)` represents the functor
`T ↦ Hom_{L'}(T ×_L L', B')` on schemes over `L`, with `ε` the counit: `R`
is the Weil restriction `Res_{L'/L} B'`.

The group structure of `R` is part of the data of the abelian scheme `R`,
and the requirement that `ε` be a homomorphism determines it: by the
bijection for `T = R ×_L R`, the multiplication of `R` is the unique
`L`-morphism whose base change followed by `ε` is the multiplication of
`B'` applied to the base changes of the two projections followed by `ε`.
Thus the group law of `R` is the Weil restriction of that of `B'`.

## Relation to the source

The statement is derived from S. Bosch, W. Lütkebohmert and M. Raynaud,
*Néron models*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 21,
Springer, 1990 (registered as `bosch-lutkebohmert-raynaud-1990-neron-models`),
§7.6 (printed pp. 191–196; printed page `p` is PDF page `p + 7`).

- Printed p. 191, the definition before Lemma 1: for `S' → S` and an
  `S'`-scheme `X'`, the Weil restriction `Res_{S'/S} X'` is an `S`-scheme
  representing the functor `T ↦ Hom_{S'}(T ×_S S', X')` on `S`-schemes.
  The bijection of the statement is this representability. Its
  representing element is `ε`, the morphism `R ×_L L' ⟶ B'` that
  corresponds to the identity of `R` (printed p. 192).
- Printed p. 192: the Weil restriction of a group scheme is a group
  scheme, the functor `T ↦ X'(T ×_S S')` being group-valued; and Weil
  restriction commutes with base change on `S`.
- Theorem 4 (printed p. 194): if `S' → S` is finite and locally free and
  every finite set of points of each fibre of `X' → S` lies in an affine
  open subscheme of `X'`, the Weil restriction exists. An abelian variety
  over a field is projective, so it satisfies this condition.
- Proposition 5 (printed pp. 195–196): if `S' → S` is finite and locally
  free, the Weil restriction is smooth if `X'` is, and quasi-compact and
  proper if `X'` is and `S' → S` is étale. The proof reduces, after an
  étale base change on `S`, to the case `S' = ∐ S_i` of copies of `S`,
  where the Weil restriction is the fibre product over `S` of the
  restrictions of `X'` to the `S_i`.

For a finite separable extension `L → L'` the morphism `g` is finite
étale. Let `B'` be an abelian scheme over `L'`. Theorem 4 and
Proposition 5 give a smooth proper group scheme `R = Res_{L'/L} B'` over
`L`, commutative because `B'` is. Over an algebraic closure `L̄` of `L`,
`L' ⊗_L L̄ ≅ L̄^n` with `n = [L' : L]`, so by base change and the product
decomposition above, `R ×_L L̄` is the product over `L̄` of the `n` base
changes of `B'` along the embeddings `L' → L̄`. Each of these is connected,
so `R ×_L L̄` is connected and `R` is geometrically connected. Hence `R` is
an abelian scheme over `L`. The book does not state this consequence in
this form; it is the combination of the results listed above.
