# Statement: fixed points of a quasi-semisimple automorphism of a connected reductive group

`Langlands.GroupScheme.QuasiSemisimpleFixedStatement.{u} : Prop` is a statement-only,
`Prop`-valued definition. This module does not prove it, and it adds no other definitions,
theorems or axioms. It imports:

- [`EndomorphismFixedSubgroup`](EndomorphismFixedSubgroup.md), which provides the subgroup
  functor `endomorphismFixedSubgroup`;
- [`IdentityComponent`](IdentityComponent.md), which provides `identityComponent` and its
  inclusion `identityComponentι`;
- [`Absolute.Borel`](Absolute/Borel.md), which provides `IsBorelPair`, and through its
  imports `IsMaximalTorus`, `IsConnectedReductive` and `IsClosedSubgroup`;
- [`Rational.TorusCentralizer`](Rational/TorusCentralizer.md), which provides
  `torusCentralizer`.

It also uses `SubgroupFunctor.range` and `SubgroupFunctor.IsRepresentedBy` from
[`SubgroupFunctor`](SubgroupFunctor.md). `GroupScheme S` is `Grp (Over S)`.

It states parts (1), (3) and (4) of the structure theorem of Steinberg for an automorphism
that preserves a Borel pair, in the form of Kottwitz–Shelstad, Theorem 1.1.A: the identity
component of the fixed points is reductive, and the centralizer in `G` of each of its maximal
tori is a maximal torus of `G`. The automorphism need not have finite order.

## Statement and quantifiers

The proposition quantifies over:

- an algebraically closed field `K : Type u` of characteristic zero;
- a group scheme `G` over `Spec K` with a proof `hG : IsConnectedReductive G`. This says that
  `G` is smooth, affine and connected over `K`, and that the unipotent radical of its base
  change to an algebraic closure of `K` is trivial;
- an automorphism `α : G ≅ G` of the group scheme `G`;
- a Borel pair `(b, t)` of `G`: group schemes `B` and `T` (the latter commutative) with
  `b : B ⟶ G` and `t : T.toGrp ⟶ G` such that `IsBorelPair b t`, that is, `b` is a Borel
  subgroup, `t` is a maximal torus and `t` factors through `b`;
- the hypotheses `SubgroupFunctor.range (b ≫ α.hom) = SubgroupFunctor.range b` and
  `SubgroupFunctor.range (t ≫ α.hom) = SubgroupFunctor.range t`. They say that `α` maps the
  image subgroup functors of `b` and `t` onto themselves, that is, `α(B) = B` and `α(T) = T`;
- a group scheme `C` over `Spec K` and a homomorphism `j : C ⟶ G` with
  `(endomorphismFixedSubgroup α.hom).IsRepresentedBy j` and `hclosed : IsClosedSubgroup j`.

`endomorphismFixedSubgroup α.hom` is the subgroup functor of `G` whose points over a
`K`-scheme `U` are the `g ∈ G(U)` with `g ≫ α.hom = g`. It is the scheme-theoretic fixed
locus `G^α`. The condition `IsRepresentedBy j` means that the underlying morphism of `j` is
a monomorphism and that the image subgroup functor of `j` equals this fixed subgroup.
`IsClosedSubgroup j` says that the underlying morphism of schemes of `j` is a closed
immersion.

## Conclusion

The conclusion is an existential `∃ hC : Smooth C.X.hom, P₁ ∧ P₂`:

1. `C` is smooth over `K`.
2. `P₁`: with that smoothness, the identity component `H = identityComponent C` is connected
   reductive.
3. `P₂`: for every commutative group scheme `S` and every maximal torus
   `s : S.toGrp ⟶ H` of `H`, there are a commutative group scheme `T'` and a maximal torus
   `t' : T'.toGrp ⟶ G` of `G` such that `t'` represents
   `torusCentralizer (s ≫ identityComponentι C ≫ j)`. This subgroup functor is the
   centralizer in `G` of the torus `S`, mapped to `G` through `H ⊆ C ⊆ G`: its points over
   `U` are the `g ∈ G(U)` that commute, after every base change `V ⟶ U`, with every point of
   `S(V)` mapped into `G`.

The published `identityComponent` needs `Smooth C.X.hom` and `IsAffineHom C.X.hom` as
instances. The first is the witness `hC`. The second is derived inside the statement and is
not a hypothesis: `j` is a closed immersion, hence affine, and `G → Spec K` is affine by
`hG.isAffineHom`; the composite is the structure morphism of `C` by `Over.w`. This is the
same construction as in `FiniteOrderFixedReductiveStatement`.

The proposition does not assume that a closed representative exists. Existence is the
published theorem `endomorphismFixedSubgroup_isClosedRepresentable` in
[`EndomorphismFixedSubgroup`](EndomorphismFixedSubgroup.md), for `G` separated over the
base, which holds since `G` is affine.

## Sources

R. E. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999).
It is registered as `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, file
`Kottwitz-Shelstad--Foundations of twisted endoscopy (Asterisque 255)--1999.pdf` (SHA-256
`1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`). In Chapter 1 the
printed page number is the PDF page number minus 5. The quotations below follow the PDF's
text layer, with its notation restored: `G¹`, `B¹`, `T¹`, `T^θ`.

- §1.1, printed p. 13 (PDF p. 18): "We start with a connected reductive group G over a field
  F of characteristic zero. By a pair in G we mean a couple (B, T), with B a Borel subgroup
  of G and T a maximal torus in B".
- Same page: "Suppose that θ is an automorphism of G defined over F. We call θ
  quasi-semisimple if the restriction of θ to the derived group of G is semisimple. Since F
  has characteristic zero θ is quasi-semisimple if and only if it preserves a pair (B, T) in
  G, i.e. we have θ(B) = B and θ(T) = T (see [St, Sect. 9]). Then write G¹ for the identity
  component of the group of fixed points of θ in G. We have the following structure result,
  due to Steinberg."
- Theorem 1.1.A, same page: "(1) G¹ is reductive." "(2) Suppose that the pair (B, T) in G
  is θ-stable. Set B¹ = B ∩ G¹ and T¹ = T ∩ G¹. Then (B¹, T¹) is a pair in G¹." "(3) Let
  (B¹, T¹) be a pair in G¹. Then there exists a θ-stable pair in G such that B¹ = B ∩ G¹
  and T¹ = T ∩ G¹." "(4) With T and T¹ as above, we have T = Cent(T^θ, G) = Cent(T¹, G)."
- Printed p. 14 (PDF p. 19): "Most of this is proved in [St]. The rest is
  straightforward." Here [St] is R. Steinberg, *Endomorphisms of linear algebraic groups*,
  Mem. Amer. Math. Soc. 80 (1968).

Kottwitz–Shelstad work with the groups of points over an algebraic closure of `F`; the
present statement takes `K` algebraically closed from the start.

## Derivation from the source

- **The pair.** `IsBorelPair b t` is a pair `(B, T)` in `G` in the sense of
  Kottwitz–Shelstad, and the two range hypotheses say `α(B) = B` and `α(T) = T`. So `α`
  preserves a pair and is quasi-semisimple; Theorem 1.1.A applies to `θ = α`.
- **Smoothness.** `C` is a closed subgroup scheme of the finite type `K`-group `G`, hence a
  group scheme of finite type over a field of characteristic zero, and is smooth by Cartier's
  theorem. Its identity component is then the reduced identity component `G¹` of the group
  of fixed points.
- **Reductivity.** `P₁` is Theorem 1.1.A(1).
- **Centralizers.** Let `s` be a maximal torus of `H = G¹` with image `T¹`. A maximal torus
  of a connected group lies in a Borel subgroup `B¹` of it, so `(B¹, T¹)` is a pair in `G¹`.
  Part (3) gives an `α`-stable pair `(B', T')` of `G` with `T¹ = T' ∩ G¹`, and part (4)
  gives `Cent(T¹, G) = T'` on points. The scheme-theoretic centralizer of a torus in the
  affine group `G` is a closed subgroup scheme, smooth by Cartier's theorem; it contains the
  closed subgroup `T'` and has the same `K`-points, so over the algebraically closed field
  `K` it equals `T'`. A maximal torus `t' : T'.toGrp ⟶ G` with this image represents
  `torusCentralizer (s ≫ identityComponentι C ≫ j)`.
- **Representatives.** A subgroup functor determines a representing monomorphism up to
  unique isomorphism over `G`, so the conclusion is stated for every closed representative.

These steps are proof obligations; this definition does not prove them.

## Scope

All objects are in universe `u`. The proposition does not state:

- part (2) of Theorem 1.1.A, the Borel subgroup `B¹ = B ∩ G¹` in part (3), or that the
  maximal torus `T'` of the conclusion can be chosen `α`-stable;
- the equality `T = Cent(T^θ, G)` for the full fixed group `T^θ`;
- the theorem over a field that is not algebraically closed, or in positive
  characteristic, where the scheme-theoretic fixed locus can fail to be smooth;
- any statement about the component group of `C`, which can be nontrivial.

## Relation to the Library

- `FiniteOrderFixedReductiveStatement` in
  [`FiniteOrderFixedReductiveStatement`](FiniteOrderFixedReductiveStatement.md) states the
  smoothness and reductivity conclusions for an automorphism `α` with `α ^ m = 1`, `m`
  invertible in the base field, over any field.
- `FixedTorusCentralizerStatement` in
  [`Endoscopy.Weighted.FixedTorusCentralizer`](../Endoscopy/Weighted/FixedTorusCentralizer.md)
  states the centralizer conclusion for an automorphism of finite order over a field of
  characteristic zero.
- `IsQuasiSemisimple θ p` in
  [`Stabilization.TwistedElliptic.StableCentralizer`](../Stabilization/TwistedElliptic/StableCentralizer.md)
  is the hypothesis of the present proposition for `K` the algebraic closure of the base
  field and `α` the base change of the automorphism `adjointAt θ p`: it asks for a Borel
  pair of the base change of `G` whose image subgroup functors this base change preserves.
