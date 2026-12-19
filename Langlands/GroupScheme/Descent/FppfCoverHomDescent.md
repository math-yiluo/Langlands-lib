# Descent of homomorphisms along fppf covering families

Module `Langlands.GroupScheme.Descent.FppfCoverHomDescent`.

## Mathematical content

Let `S` be a scheme and `𝒰 = (U_i → S)_i` a covering family of `S` by flat morphisms
locally of finite presentation (a `Scheme.Cover` for the precoverage
`@Flat ⊓ @LocallyOfFinitePresentation`). Let `C` and `D` be group schemes over `S`, and
for each `i` let `a_i : C_{U_i} ⟶ D_{U_i}` be a homomorphism of group schemes over
`U_i`. Suppose the `a_i` are compatible: for any two members `i, j` and any points
`x` of `C ×_S U_i` and `y` of `C ×_S U_j` with values in a common scheme and with the
same image in `C`, the images of `a_i(x)` and `a_j(y)` in `D` agree (`Compatible`). Then there is a unique homomorphism `a : C ⟶ D`
over `S` whose base change to each `U_i` is `a_i`.

This is fppf descent of morphisms (the fppf topology on schemes is subcanonical), in
the form used for homomorphisms of group schemes; compare SGA 3, Exposé IV, 6.3.1, and
the étale version `Langlands.GroupScheme.Descent.EtaleCoverHomDescent`, of which this
module is the fppf analogue.

## Lean declarations

- `schemeHom_ext`: two scheme maps out of a scheme over `S` agree when their
  pullbacks to all members of the cover agree.
- `restriction`, `restrictionFaithful`: restriction of schemes over `S` to all
  members of the cover, a faithful functor.
- `Compatible a`: the agreement condition on the local homomorphisms.
- `underlying`, `underlying_fac`, `underlying_over`, `overHom`, `pullback_overHom`:
  the descended morphism of underlying schemes, built from the fact that the pulled-back
  covering family of `C` is an effective epimorphic family.
- `componentGroupHom`, `overHom_isMonHom`: the descended morphism respects the group
  laws, because restriction to the cover is faithful and monoidal.
- `hom`, `baseChange_hom`: the descended homomorphism of group schemes and its base
  changes.
- `groupHom_ext`, `unique`: homomorphisms are determined by their base changes to the
  cover, so the descended homomorphism is the unique one with the given base changes.

## Proof

The proofs follow the étale version line by line, replacing the étale precoverage by
the fppf one. The only geometric input is that a covering family by flat morphisms
locally of finite presentation pulls back to an effective epimorphic family
(`RelativeDerived.effectiveEpiFamily_fppfCover`, which rests on the fppf topology on
schemes being subcanonical).
