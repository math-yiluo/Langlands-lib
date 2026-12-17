# The Grassmannian under restriction of the coefficient ring

Let \(\sigma : K \to L\) be a homomorphism of commutative rings and \(G\) a
group scheme over \(\operatorname{Spec} K[[t]]\). Write \(G_\sigma\)
(`baseGroup σ G`) for the base change of \(G\) along the map
\(\operatorname{Spec} L[[t]] \to \operatorname{Spec} K[[t]]\) given by
\(\sigma\) on coefficients (`discBase σ`). An \(L\)-algebra \(A\) is a
\(K\)-algebra through \(\sigma\) (`resσ σ`, restriction of scalars). The
module `Langlands.GroupScheme.Loop.GrassmannianRestrict` identifies the
Grassmannian of \(G\) on \(A\), viewed as a \(K\)-algebra, with the
Grassmannian of \(G_\sigma\) on \(A\), naturally in \(A\).

**Main results.**

- `comparison σ G : resσ σ ⋙ grassmannian G ⟶ grassmannian (baseGroup σ G)`
  is a natural transformation of functors on commutative \(L\)-algebras.
- `comparison_bijective A`: each component of `comparison σ G` is bijective.

## Construction

Both Grassmannians consist of framed torsors on the same scheme
\(\operatorname{Spec} A[[t]]\): the disc of \(A\) as a \(K\)-algebra and as an
\(L\)-algebra have the same underlying scheme, and the same holds for the
punctured discs. Only the acting groups differ. Since the composite of the
disc structure map of \(A\) over \(L\) with `discBase σ` is the disc
structure map of \(A\) over \(K\) (`discSpec_hom`), the pullback comparison
`Langlands.GroupScheme.Descent.pullbackComparison` (module
`Langlands.GroupScheme.Descent.Data`) gives an isomorphism of group schemes
`groupIso σ G A` between the disc group of \(G_\sigma\) over \(A\) and the
disc group of \(G\) over \(A\) as a \(K\)-algebra.

`toFramed` changes the acting group of a framed torsor along this
isomorphism and keeps the frame; `ofFramed` changes it back. Since changing
the group along an isomorphism and then along its inverse gives back an
isomorphic torsor by the identity map (`FppfTorsor.changeGroupCancel`), the
two constructions are mutually inverse up to framed isomorphism
(`toFramed_ofFramed`, `ofFramed_toFramed`). Both respect framed isomorphism
(`toFramed_rel`, `ofFramed_rel`). This gives the components of `comparison`
and their bijectivity.

## Naturality

For a map \(g : A \to A'\) of \(L\)-algebras, `toFramed_map_rel` shows that
pulling back along the disc map of \(g\) and then changing the group agrees,
up to framed isomorphism, with changing the group and then pulling back.
Two inputs are used.

- `groupIso_naturality`: the group isomorphisms `groupIso σ G A` and
  `groupIso σ G A'` commute with the pullback comparisons attached to
  \(g\) over \(K\) and over \(L\) (`discComparison`). This is an instance
  of `comparison_square`, which follows from
  `Descent.pullbackComparison_assoc` (module
  `Langlands.GroupScheme.Descent.Reindex`).
- `changeGroup_pullback_square`: for a torsor \(P\), a morphism \(f\) of
  base schemes and a commuting square of group isomorphisms
  \(\iota' \circ c_2 = c_1 \circ f^*\iota\), the torsors obtained by
  pulling back along \(f\) and changing the group along \(c_2\) and then
  \(\iota'\), and by changing the group along \(\iota\), pulling back and
  changing the group along \(c_1\), are isomorphic by an isomorphism whose
  underlying morphism of schemes is the identity. It composes
  `FppfTorsor.changeGroupTrans`, `reindex` (equal group isomorphisms give
  isomorphic changes of group) and `FppfTorsor.changeGroupPullback`.

Since the isomorphism is the identity on underlying schemes, it carries one
frame to the other.
