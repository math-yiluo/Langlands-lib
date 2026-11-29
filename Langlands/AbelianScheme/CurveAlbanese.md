# Smooth proper curves and the Albanese property of a curve

The module `Langlands/AbelianScheme/CurveAlbanese.lean` defines two
predicates for a morphism of schemes `c : C ⟶ S` in universe `u`:

- `IsSmoothProperCurve c`, that `C` is a smooth proper curve over `S` with
  geometrically connected fibres;
- `IsAlbanese c J F`, the Albanese universal property of `C` for an abelian
  scheme `J` over `S` and a morphism `F : C ×_S C ⟶ J`, stated without a
  base point.

Both are definitions only; the module proves nothing about them.

## `IsSmoothProperCurve`

`IsSmoothProperCurve c` is the conjunction of

- `SmoothOfRelativeDimension 1 c` (Mathlib's smoothness of relative
  dimension one),
- `IsProper c`,
- `GeometricallyConnected c`.

Over a field `k`, this is a complete nonsingular curve over `k` in the
conventions of Milne, *Abelian varieties* (1986), "Conventions": a variety
over `k` is a separated scheme of finite type over `k` whose base change to
an algebraic closure `k̄` is integral (in particular geometrically
connected), and it is nonsingular if its base change to `k̄` is regular; a
curve is a variety of dimension one. Indeed a smooth proper geometrically
connected `k`-scheme of relative dimension one is separated and of finite
type, its base change to `k̄` is smooth, hence regular and reduced, and
connected, hence integral since it is normal; conversely such a variety is
smooth of relative dimension one. The Jacobian variety of Milne,
*Jacobian varieties*, is defined for these curves.

## `IsAlbanese`

Let `c : C ⟶ S`, let `J` be an abelian scheme over `S` (an
`AbelianScheme S`), and let `F : pullback c c ⟶ J.X.left`, a morphism from
the fibre product `C ×_S C` to the scheme underlying `J`. Write `η[B.X].left`
for the unit section `S ⟶ B` of an abelian scheme `B`,
`pullback.fst c c : C ×_S C ⟶ C` for the first projection and
`pullback.diagonal c : C ⟶ C ×_S C` for the diagonal. Say that a morphism
`φ : C ×_S C ⟶ B` *vanishes on the diagonal* if
`pullback.diagonal c ≫ φ = c ≫ η[B.X].left`, that is, the diagonal followed
by `φ` is the structure morphism of `C` followed by the unit section.

`IsAlbanese c J F` is the conjunction of

1. `F ≫ J.X.hom = pullback.fst c c ≫ c`: `F` is a morphism over `S`;
2. `pullback.diagonal c ≫ F = c ≫ η[J.X].left`: `F` vanishes on the
   diagonal;
3. for every abelian scheme `B` over `S` and every morphism
   `φ : pullback c c ⟶ B.X.left` over `S` (`φ ≫ B.X.hom =
   pullback.fst c c ≫ c`) vanishing on the diagonal, there is a unique
   homomorphism `f : J ⟶ B` of abelian schemes with `F ≫ hom f = φ`.

Here `hom f : J.X.left ⟶ B.X.left` is the morphism of schemes underlying
`f`, from `Langlands/AbelianScheme/Basic.lean`. The universal property
determines the pair `(J, F)` up to a unique isomorphism of abelian schemes
compatible with the maps from `C ×_S C`.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), §6, PDF pp. 20–21. Throughout
§6, `C` is a complete nonsingular curve of genus `g > 0` over a field `k`
and `J` is its Jacobian.

- Before Proposition 6.4 (PDF p. 20): when `C` has a `k`-rational point
  `P`, `F : C × C → J` is `(P₁, P₂) ↦ f^P(P₁) - f^P(P₂)`, independent of
  `P`; by Galois descent `F` is defined over `k` whether or not `C` has a
  `k`-rational point, and it is zero on the diagonal `Δ` of `C × C`.
- Proposition 6.4 (PDF p. 20): for an abelian variety `A` over `k` and any
  map `φ : C × C → A` with `φ(Δ) = 0`, there is a unique homomorphism
  `ψ : J → A` with `ψ ∘ F = φ`.
- Remark 6.5 (PDF p. 21): this says that `(J, F)` is the Albanese variety
  of `C` in the sense of Lang, and `(J, F)` is characterized by the
  universal property of Proposition 6.4.

The predicate `IsAlbanese` is this universal property, written for a
morphism `c : C ⟶ S` over an arbitrary base scheme. Over `S = Spec k`:

- maps of varieties over `k` are `k`-morphisms (Milne, *Abelian varieties*,
  "Conventions": a morphism of varieties over `k` is defined over `k`), so
  the maps `φ` of the source are the morphisms `C ×_k C ⟶ B` over `Spec k`;
- abelian varieties over `k` are the abelian schemes over `Spec k`;
- `φ(Δ) = 0` is the condition that `φ` vanishes on the diagonal, as above;
- the order of composition is reversed: `F ≫ hom f` is `f ∘ F`.

So, for a smooth proper geometrically connected curve `C` of positive genus
over a field `k`, its Jacobian `J` with Milne's map `F` satisfies
`IsAlbanese c J F` by Proposition 6.4. The predicate needs no rational
point on `C`, which is why the base-point-free form of Proposition 6.4 is
used rather than the pointed form of Proposition 6.1.

The source treats positive genus. A curve of genus zero over `k` has the zero
abelian variety as its Jacobian; this case is not used in the source and the
module states nothing about it.

Over a base other than a field, the module only defines the predicate; it
makes no claim that a curve over a general base has an Albanese scheme.
