# Base change of the Albanese property of a curve

`Langlands.AbelianScheme.CurveAlbaneseBaseChangeStatement` says that the
Albanese property of a smooth proper geometrically connected curve over a
field is preserved by finite separable extension of the base field: if
`(J, F)` is an Albanese pair of `C`, then the base change of `(J, F)` is an
Albanese pair of the base-changed curve. The module states the proposition
and does not prove it.

## Statement

The universe is `u`. The data are:

- fields `L` and `L'` with an `L`-algebra structure on `L'`, and the
  hypotheses `Module.Finite L L'` and `Algebra.IsSeparable L L'` (so
  `L → L'` is a finite separable field extension); write
  `g = Spec.algebraMap L L' : Spec L' ⟶ Spec L`;
- a scheme `C` with `c : C ⟶ Spec L` such that `IsSmoothProperCurve c`;
- an abelian scheme `J` over `Spec L` and `F : C ×_L C ⟶ J` (a morphism
  `pullback c c ⟶ J.X.left`) with `IsAlbanese c J F`.

Both predicates are defined in `Langlands/AbelianScheme/CurveAlbanese.lean`.
Write `C' = pullback c g` with `c' = pullback.snd c g : C' ⟶ Spec L'`, and
`J' = (baseChange g).obj J`, the abelian scheme over `Spec L'` whose
underlying scheme `J'.X.left` is `pullback J.X.hom g`.

The conclusion is that there is a morphism
`F' : C' ×_{L'} C' ⟶ J'.X.left` (from `pullback c' c'`) such that

1. `F' ≫ pullback.fst J.X.hom g`, the composite of `F'` with the
   projection `J'.X.left ⟶ J.X.left`, equals the canonical morphism
   `pullback.map … : C' ×_{L'} C' ⟶ C ×_L C` (induced by the projections
   `pullback.fst c g : C' ⟶ C` on both factors and by `g`) followed by
   `F`; and
2. `IsAlbanese c' J' F'`.

The first condition fixes the composite of `F'` with the first projection
of `J'.X.left = J.X.left ×_L Spec L'`. The second condition contains
`F' ≫ J'.X.hom = pullback.fst c' c' ≫ c'`, which fixes the composite with
the second projection. So `F'` is the base change of `F`, and the
statement says that `(J', F')`, the base change of `(J, F)`, has the
Albanese property of `C'`.

Only finite separable extensions are covered. This is the case used in
`Langlands/AbelianScheme/JacobianPotentialSemiabelianReduction.lean`,
where `L → L'` is the extension given by the semistable reduction theorem
for curves, and it is the case where the Weil restriction argument below
applies.

## Relation to the sources

The statement is derived: neither source states it in this form. Two
arguments give it.

### Weil restriction

S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron models* (registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`), §7.6 (printed
pp. 191–196, PDF pp. 198–203).

- For a finite locally free `h : S' → S` and an `S'`-scheme `X'`, the Weil
  restriction `R = Res_{S'/S} X'` is an `S`-scheme with a bijection
  `Hom_S(T, R) ≅ Hom_{S'}(T ×_S S', X')`, natural in the `S`-scheme `T`
  (printed p. 191, Lemma 1). The Weil restriction of a group scheme is a
  group scheme, and Weil restriction commutes with base change on `S`
  (printed p. 192).
- Theorem 4 (printed p. 194): the Weil restriction exists if every finite
  set of points of each fibre of `X'` lies in an affine open subscheme;
  this holds for an abelian variety, which is projective.
- Proposition 5 (printed pp. 195–196): smoothness passes from `X'` to `R`,
  and properness does if `S' → S` is étale.

Let `L → L'` be finite separable, so that `Spec L' → Spec L` is finite
étale, and let `B'` be an abelian scheme over `Spec L'`. By Theorem 4 and
Proposition 5, `R = Res_{L'/L} B'` is a smooth proper group scheme over
`L`. Over an algebraic closure `L̄` of `L` we have
`L' ⊗_L L̄ ≅ L̄^n`, and base change gives `R_{L̄} ≅ ∏_σ B'_σ`, the product
of the base changes of `B'` along the `n` embeddings `σ : L' → L̄`; so `R`
is geometrically connected and hence an abelian scheme over `Spec L`.

The adjunction bijection, for `T = C ×_L C` and `T = J`, turns the
Albanese property of `(J, F)` over `L` into that of `(J', F')` over `L'`:

- `F'` is the base change of `F`, so `F' ≫ J'.X.hom` is the first
  projection followed by `c'` and `F'` vanishes on the diagonal, because
  `C' ×_{L'} C' = (C ×_L C) ×_L L'` and the diagonal of `c'` is the base
  change of the diagonal of `c`.
- An `L'`-morphism `φ' : C' ×_{L'} C' ⟶ B'` corresponds to an
  `L`-morphism `φ : C ×_L C ⟶ R`. The composite of `φ` with the diagonal
  of `c` corresponds to the composite of `φ'` with the diagonal of `c'`,
  and the unit section of `R` corresponds to that of `B'`; so `φ` vanishes
  on the diagonal exactly when `φ'` does.
- The group law of `R` is the Weil restriction of that of `B'`, so a
  morphism `α : J ⟶ R` is a homomorphism exactly when the corresponding
  morphism `α' : J' ⟶ B'` is (both conditions are equalities of morphisms
  out of `J ×_L J`, whose base change is `J' ×_{L'} J'`). Naturality of
  the bijection gives `α ∘ F = φ` exactly when `α' ∘ F' = φ'`.

So the homomorphisms `α'` with `α' ∘ F' = φ'` correspond bijectively to
the homomorphisms `α` with `α ∘ F = φ`, of which there is exactly one by
the Albanese property of `(J, F)`.

### Jacobians

J. S. Milne, *Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), gives the statement for any
field extension.

- Theorem 1.1 (PDF p. 2): for a complete nonsingular curve `C` over a field
  `k` there are an abelian variety `J` (the Jacobian) and a morphism of
  functors `ι : P⁰_C → J`, where `P⁰_C(T)` is the group of invertible
  sheaves on `C × T` of degree zero on the fibres modulo those pulled back
  from `T`, such that `ι(T)` is an isomorphism whenever `C(T)` is nonempty.
  The discussion after the theorem (PDF pp. 2–3) shows that `(J, ι)` is
  determined up to unique isomorphism by this property. Remark 1.7
  (PDF p. 4) says that `J` represents the étale sheaf associated with
  `P⁰_C`.
- §6 (PDF pp. 19–21), for genus `g > 0`: the morphism `F : C × C → J`,
  `(P₁, P₂) ↦ f^P(P₁) − f^P(P₂)` for a rational point `P`, is independent of
  `P` and descends to the ground field; it vanishes on the diagonal.
  Proposition 6.4 and Remark 6.5: every morphism `φ : C × C → A` to an
  abelian variety with `φ(Δ) = 0` is `α ∘ F` for a unique homomorphism
  `α : J → A`; the pair `(J, F)` is characterized by this property.

The universal property of `IsAlbanese` determines `(J, F)` up to unique
isomorphism, so `(J, F)` is isomorphic to the Jacobian of `C` with Milne's
map `F` if the genus is positive, and to the pair `(0, 0)` if the genus is
zero.

- Positive genus. For an `L'`-scheme `T`, the scheme `C' ×_{L'} T` is
  `C ×_L T`, so `P⁰_{C'}(T) = P⁰_C(T)`, and `J'(T) = J(T)`. Hence `ι`
  restricts to a morphism of functors `P⁰_{C'} → J'` on `L'`-schemes which is
  an isomorphism whenever `C'(T)` is nonempty, and `J'` is the Jacobian of
  `C'` by the uniqueness in Theorem 1.1. Milne's map `F` corresponds under
  `ι` to the class of the invertible sheaf of the divisor `Δ₁ − Δ₂` on
  `C × (C × C)`, where `Δⱼ` is the graph of the `j`-th projection
  `C × C → C`; this sheaf, and so the map, commutes with the base change to
  `L'`. So the base change of `F` is Milne's map for `C'`, and Proposition
  6.4 over `L'` gives the Albanese property of `(J', F')`. The genus of `C'`
  equals that of `C`, since `H¹(C, 𝒪_C)` commutes with flat base change.
- Genus zero. The Jacobian is zero, since its dimension is the genus
  (Milne, Proposition 2.1, PDF pp. 5–6), and so are `J` and `J'`. Over an
  algebraic closure of `L'` the curve `C'` becomes the projective line, so
  every morphism from `C' ×_{L'} C'` to an abelian variety over `L'` is
  constant after that extension (Milne, *Abelian varieties*, registered as
  `milne-abelian-varieties-1986-author-2022`, Corollary 3.9, PDF p. 6), and
  hence, if it vanishes on the diagonal, zero. Every such morphism then
  factors uniquely through the zero morphism `F'` by the zero
  homomorphism.
