# Stable quasi-affine covers of smooth group schemes with descent data over a DVR extension

The module `Langlands.GroupScheme.Descent.DvrSmoothStableQuasiAffineCoverStatement` states a
proposition derived from Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5
Theorem 1 (printed p. 157) and §6.1 Theorem 6(b) (printed p. 136) (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, file SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`; printed page `p` is
PDF page `p + 7`). The module states a proposition and proves nothing.

## The proposition

`Langlands.GroupScheme.Descent.DvrSmoothStableQuasiAffineCoverStatement.{u}` has exactly the
hypotheses of `Langlands.GroupScheme.Descent.DvrSmoothGroupSchemeDescentStatement`
(module `Langlands.GroupScheme.Descent.DvrSmoothEffectivityStatement`). It quantifies over

- types `R R' : Type u` which are domains and discrete valuation rings
  (`IsDomain`, `IsDiscreteValuationRing`), with an algebra structure `Algebra R R'` making
  `R'` a faithfully flat `R`-module (`Module.FaithfullyFlat R R'`);
- a group scheme `G : GroupScheme (Spec R')` whose structure morphism `G.X.hom` is smooth,
  separated, locally of finite type and quasi-compact;
- an actual Čech descent datum `D : Datum p G` along
  `p := Spec.map (CommRingCat.ofHom (algebraMap R R')) : Spec R' ⟶ Spec R`
  (module `Langlands.GroupScheme.Descent.Data`).

It asserts that every point `x` of the underlying scheme `G.X.left` lies in an open subset
`W : G.X.left.Opens` such that

- `D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W`, and
- the open subscheme `W.toScheme` is quasi-affine, in the sense of Mathlib's class
  `AlgebraicGeometry.Scheme.IsQuasiAffine` (quasi-compact, with `W → Spec Γ(W, ⊤)` an
  immersion; Stacks Project, Tag 01P6).

Here `D.source` and `D.target` are the two endpoint maps of the relation scheme of `D`
(module `Langlands.GroupScheme.Descent.DatumRelation`). The relation scheme is the underlying
scheme of the pullback `(fst p)*G` of `G` along the first projection
`fst p : Spec R' ×_{Spec R} Spec R' ⟶ Spec R'`; `D.source` is the projection of this pullback
to `G`, and `D.target` is the overlap isomorphism `D.overlap` followed by the projection of
the pullback `(snd p)*G` along the second projection to `G`.

## Correspondence with the source

BLR §6.1, printed p. 135: for an `S'`-scheme `X'` with a descent datum `φ : p₁*X' → p₂*X'`,
an open subscheme `U'` of `X'` is *stable under* `φ` if `φ` restricts to an isomorphism
`p₁*U' ≅ p₂*U'`. With `X' = G`, `S' = Spec R'` and `φ = D.overlap`, the open `p₁*U'` of the
relation scheme is `D.source ⁻¹ᵁ U'` and the inverse image under `φ` of `p₂*U'` is
`D.target ⁻¹ᵁ U'`. Since `φ` is an isomorphism, `U'` is stable under `φ` exactly when
`D.source ⁻¹ᵁ U' = D.target ⁻¹ᵁ U'`. So the proposition says that `G` is covered by quasi-affine
open subschemes stable under the datum.

BLR §6.1 Theorem 6(b), printed p. 136: let `p : S' → S` be faithfully flat and quasi-compact,
with `S` and `S'` affine. A descent datum on an `S'`-scheme `X'` is effective if and only if
`X'` can be covered by quasi-affine open subschemes stable under the datum. For
`S = Spec R` and `S' = Spec R'`, the morphism `p` is affine, hence quasi-compact, and it is
faithfully flat. Thus, for a datum on a scheme, the covering condition of this proposition is
BLR's criterion for the effectivity asserted in BLR §6.5 Theorem 1 (the descent of the smooth,
separated `R'`-group scheme `G'` of finite type along `R → R'`; see the Markdown page of
`Langlands.GroupScheme.Descent.DvrSmoothEffectivityStatement`). In this sense the proposition
is the group case of BLR 6.5/1 in the form of the criterion 6.1/6(b). The descent of the group
structure and of the four properties of the structure morphism, which
`DvrSmoothGroupSchemeDescentStatement` also asserts, is not part of this proposition.

Quasi-affine is taken absolutely, for the scheme `W.toScheme`. Since `Spec R'` is affine,
this agrees with BLR's quasi-affine open subschemes of `X'` in Theorem 6(b).

## Proof in the source

BLR prove 6.5/1 on printed pp. 159–162. They show that the descent is effective on generic
fibres, by a limit argument and Galois descent; that it is effective when there is an
`R'`-dense open subscheme of `G'` stable under the datum on which the descent is effective,
using the quasi-projectivity of torsors (BLR §6.4) and the descent of schemes with an ample
invertible sheaf (BLR §6.1 Theorem 7, printed p. 138); and they reduce the general case to
that one. For affine `S` and `S'`, BLR sketch the proof of §6.1 Theorem 7 (printed p. 138) by
covering `X'` with quasi-affine open subschemes `X'_{l'}`, the loci where a global section `l'`
of a power of the ample sheaf generates it, for sections `l'` that descend; these open
subschemes are stable under the datum, and Theorem 6 gives the descent.

## Use

The morphism `p : Spec R' ⟶ Spec R` is affine, flat, quasi-compact and surjective. By BLR
§6.1 Theorem 6(b), the proposition makes the datum `D` effective on the underlying scheme of
`G`; by the full faithfulness of Theorem 6(a) the group structure descends with it, and the
four properties of the structure morphism descend along `p`. In this way the proposition
gives `DvrSmoothGroupSchemeDescentStatement`. Conversely, `DvrSmoothGroupSchemeDescentStatement`
implies the proposition: the inverse images in `G` of the affine opens of the descended group
are affine opens of `G` stable under `D`. This module proves neither implication.
