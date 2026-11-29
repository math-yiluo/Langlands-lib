# Quotients of algebraic groups by smooth normal closed subgroups: statement

This module defines one proposition and proves nothing. It constructs no
quotient.

## `SmoothNormalSubgroupQuotientExistenceStatement`

`SmoothNormalSubgroupQuotientExistenceStatement.{u}` says: for every field
`k : Type u`, all group schemes `G` and `N` over `Spec k` and every
group-scheme homomorphism `i : N ⟶ G` such that

1. the structure morphism `G.X.hom` is locally of finite type and
   quasi-compact, so `G` is a group scheme of finite type over `k`; it is
   *not* assumed affine, smooth, reduced or connected;
2. `N.X.hom` is smooth;
3. `IsClosedSubgroup i`: the underlying scheme morphism of `i` is a closed
   immersion;
4. `(SubgroupFunctor.range i).IsNormal`: on every test scheme `T` over
   `Spec k`, the image of `N(T)` in `G(T)` is a normal subgroup of `G(T)`
   (`SubgroupFunctor.IsNormal F` is `F.IsNormalizedBy ⊤`),

there are a group scheme `Q` over `Spec k` and a group-scheme homomorphism
`q : G ⟶ Q` such that

1. `Q.X.hom` is separated, locally of finite type and quasi-compact, so `Q`
   is a separated group scheme of finite type over `k`;
2. the underlying scheme morphism `q.hom.hom.left` is smooth;
3. `RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q`, the predicate
   of `Langlands.GroupScheme.Rational.RootSubgroupStructureStatement`, used
   unchanged. It says: the underlying scheme morphism of `q` is flat,
   surjective and locally of finite presentation, and the range functor of
   the actual pullback kernel `kernelι q` (from
   `Langlands.AbelianScheme.Kernel`) equals the range functor of `i` on
   every test scheme over `Spec k`.

The field and the universe `u` are arbitrary; `Q` lives over the same base
`Spec k` and in the same universe as `G`. Surjectivity is surjectivity of the
map of underlying topological spaces, not of rational points or of points on
each test scheme. The statement asserts only existence; it states no
universal property of `q` and does not assert that `Q` is unique. Since `i`
is a closed immersion, `SubgroupFunctor.range i` is the functor of points of
the closed subscheme `N` of `G`.

## Sources

- J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type
  over a Field*, corrected reprint, Cambridge University Press, 2022, source
  ID `milne-2022-algebraic-groups`. Printed page `p` is PDF page `p + 11`.
  - Theorem 5.14, printed p.102 / PDF p.113: every normal algebraic subgroup
    `N` of an algebraic group `G` arises as the kernel of a quotient map
    `G → Q`. For non-affine `G` it is proved on printed pp.104–105 /
    PDF pp.115–116: Theorem 5.28 (proved as Theorem B.37 of Appendix B,
    printed p.609 / PDF p.620) gives a quotient `G/N` in the sense of Definition 5.20, Proposition 5.25
    shows that `q : G → G/N` is faithfully flat, and the text after
    Theorem 5.28 gives `G/N` the group structure making `q` a quotient map
    with kernel `N`.
  - Definition 5.5, printed p.99 / PDF p.110: a homomorphism of algebraic
    groups is a quotient map if it is faithfully flat, i.e. flat and
    surjective.
  - Proposition 5.24, printed p.104 / PDF p.115: `(g, h) ↦ (g, gh)` is an
    isomorphism `G × N → G ×_{G/N} G`; Corollary 5.27, printed p.105 /
    PDF p.116: `G` is an `N`-torsor over `G/N`.
  - Definition 1.1, printed p.6 / PDF p.17: an algebraic group is a group
    object in algebraic schemes over `k`, which are schemes of finite type
    over `k` (printed p.3 / PDF p.14). Proposition 1.22, printed p.12 /
    PDF p.23: algebraic groups are separated. Definition 1.3, printed p.7 /
    PDF p.18, and Proposition 1.41, printed p.19 / PDF p.30: algebraic
    subgroups are closed subschemes. Definition 1.51(a), printed p.21 /
    PDF p.32: `H` is normal if `H(R)` is normal in `G(R)` for all
    `k`-algebras `R`.
- Brian Conrad, *A Modern Proof of Chevalley's Theorem on Algebraic Groups*,
  J. Ramanujan Math. Soc. 17 (2002), source ID
  `conrad-2002-chevalley-algebraic-groups`, p.2: for a smooth connected
  normal closed subgroup `H` of a smooth connected `k`-group scheme `G`,
  SGA 3 Exp. VI_A Thm 3.2 gives a finite-type `k`-group scheme `G/H`
  representing the fppf quotient sheaf, with `G → G/H` faithfully flat with
  scheme-theoretic kernel `H`; fppf descent along `G → G/H` and the
  isomorphism `G ×_{G/H} G ≅ H × G` show that `G/H` is smooth and separated.

The official errata page for the 2022 reprint, snapshot of 2026-11-04
(`milne-2022-algebraic-groups-errata-2026-11-04`), lists no correction to
1.1, 1.22, 1.41, 1.51, 1.63, 5.5, 5.14, 5.20–5.28 or B.37. Its p.7 entry adds
to the paragraph after Definition 1.3 that the neutral element of `G`
factors through `H`; Definition 1.3 itself is unchanged.

## Derived packaging

The statement is Milne's Theorem 5.14 specialized to smooth `N`, with two
consequences recorded as conclusions. The Lean statement transcribes it as
follows; these are formalization choices, not claims of the source.

- "Algebraic group" is encoded as a group scheme whose structure morphism is
  locally of finite type and quasi-compact, i.e. of finite type over `k`.
- "Algebraic subgroup" is encoded as a group-scheme homomorphism `i` whose
  scheme morphism is a closed immersion (Milne 1.3 and 1.41); `N` is given
  as an abstract group scheme with a homomorphic closed immersion rather
  than as a subscheme of `G`.
- Normality is required on every test scheme over `Spec k` through
  `SubgroupFunctor.IsNormal`, rather than on `k`-algebras only.
- "Quotient map" becomes flat and surjective. Local finite presentation is
  not named in the source; it holds for every morphism between schemes of
  finite type over a field, and is recorded so that `q` is an fppf morphism,
  as in `RelativeRoot.IsFppfQuotient`.
- "Kernel `N`" becomes equality of subgroup functors on all test schemes
  between the range of the actual kernel `kernelι q` and the range of `i`.
- `Q` separated and of finite type: Milne's `Q` is an algebraic group, so
  of finite type, and separated by his Proposition 1.22.
- `q` smooth: by Proposition 5.24 the base change of `q` along `q` is,
  up to isomorphism, the projection `G × N → G`, which is smooth because
  `N` is smooth over `k`; smoothness descends along the fppf morphism `q`.
  This is Conrad's descent argument on p.2 and the argument of his
  Lemma 2.1. For smooth `G` it is also Milne's Proposition 1.63,
  printed p.25 / PDF p.36 (kernel smooth ⇔ `q` smooth for group varieties).

This module does not prove that these encodings agree with Milne's notions;
the statement takes them as its definitions.

## Related Library statements

- `NormalSubgroupQuotientExistenceStatement` (module
  `Langlands.GroupScheme.NormalQuotientStatement`) is Milne's Proposition
  5.18: the same `IsFppfQuotient` conclusion for any normal closed subgroup
  of an *affine* group of finite type, with affine `Q`. The present
  statement drops affineness of `G`, assumes `N` smooth, and concludes that
  `q` is smooth and `Q` separated.
- `SmoothSubgroupQuotientExistenceStatement` (module
  `Langlands.GroupScheme.HomogeneousQuotientStatement`) treats smooth closed
  subgroups of smooth affine groups without normality, with a scheme (not a
  group) as quotient.
