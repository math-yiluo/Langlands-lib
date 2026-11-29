# Abelian varieties over infinite fields are quotients of Jacobians

`Langlands.AbelianScheme.JacobianQuotientStatement` states that every
abelian variety over an infinite field is the image of a surjective
homomorphism from the Jacobian of a curve. The module states the
proposition and does not prove it.

## Statement

The universe is `u`. For every field `k` in universe `u` with
`Infinite k`, and every abelian scheme `A` over `Spec k` (an abelian variety
over `k`), there exist

- a scheme `C` with a morphism `c : C ⟶ Spec k`,
- an abelian scheme `J` over `Spec k`,
- a morphism of schemes `F : pullback c c ⟶ J.X.left` from `C ×_k C` to
  `J`,
- a homomorphism `f : J ⟶ A` of abelian schemes,

such that

1. `IsSmoothProperCurve c`: `C` is a smooth proper geometrically connected
   curve over `k`;
2. `IsAlbanese c J F`: `F` is a `k`-morphism vanishing on the diagonal
   through which every `k`-morphism from `C ×_k C` to an abelian variety
   vanishing on the diagonal factors uniquely by a homomorphism;
3. `Surjective (hom f)`: the morphism of schemes underlying `f` is
   surjective.

Both predicates are defined in `Langlands/AbelianScheme/CurveAlbanese.lean`.
By the universal property, condition 2 determines `(J, F)` up to unique
isomorphism; for a curve of positive genus it is the Jacobian of `C` with
the map `(P₁, P₂) ↦ [P₁] - [P₂]`.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`):

- Theorem 10.1 (PDF p. 33): for any abelian variety `A` over an infinite
  field `k`, there is a Jacobian variety `J` and a surjective homomorphism
  `J → A`. (Footnote 7 adds that the theorem is also true over finite
  fields, by results of Gabber and Poonen; the Lean statement keeps the
  hypothesis that `k` is infinite.)
- The proof (PDF pp. 34–35) disposes of `dim A ≤ 1` (an elliptic curve is
  its own Jacobian), and otherwise intersects `A ⊂ ℙⁿ` with
  `dim A - 1` hyperplanes defined over `k`, chosen by Bertini's theorem, to
  obtain a nonsingular curve `C` on `A` that is geometrically connected; the
  homomorphism `J → A` is the one arising from the inclusion of `C` into `A`.
- In the conventions of the article (Milne, *Abelian varieties*, 1986,
  author's revision of 2022, registered as
  `milne-abelian-varieties-1986-author-2022`, "Conventions", PDF p. 2),
  varieties are geometrically integral and "nonsingular" means that the
  base change to `k̄` is regular, so the Jacobians of the theorem are those
  of complete nonsingular curves in the sense of `IsSmoothProperCurve`
  (see `CurveAlbanese.md`).

The translation to the Lean data:

- "Jacobian variety `J`" becomes a curve `c` with `IsSmoothProperCurve c`
  and a pair `(J, F)` with `IsAlbanese c J F`. By Proposition 6.4 and
  Remark 6.5 of *Jacobian varieties* (PDF pp. 20–21), the Jacobian of a
  curve of positive genus together with its map `F : C × C → J` has this
  universal property, and the property characterizes the pair. The curve
  need not have a `k`-rational point, which is why the base-point-free
  property is used.
- "Surjective homomorphism `J → A`" becomes a homomorphism `f : J ⟶ A` in
  the category of abelian schemes over `Spec k` whose underlying morphism of
  schemes `hom f` is surjective (Mathlib's `Surjective` for morphisms of
  schemes).
- Abelian varieties over `k` are the abelian schemes over `Spec k`.

The Lean statement does not restrict the genus of `C`; it asks for a curve
with an Albanese pair `(J, F)` and a surjection `J → A`, which the curve of
positive genus supplied by the source provides. The source's proof first
notes that elliptic curves are their own Jacobians and then treats
`dim A > 1`.
