# Smooth proper number-field models carrying an abelian scheme

`Langlands.AbelianScheme.NumberFieldAbelianModelStatement` is a proposition. This file
states it and does not prove it.

## Statement

Let `K` be a number field, `X` a scheme over `Spec K` whose structure morphism is smooth
and proper, and `A` an abelian scheme over `X` (an `AbelianScheme X.left`: a commutative
group scheme over `X` whose structure morphism is smooth, proper and has geometrically
connected fibres). Then there exist

- a finite set `S` of finite places of `K`;
- a scheme `M` over `Spec 𝓞_{K,S}`, where `𝓞_{K,S}` is the ring
  `(S : Set (FinitePlace K)).integer K` of elements of `K` that are integral at every
  finite place outside `S`, whose structure morphism is smooth and proper;
- an isomorphism `e` over `Spec K` from the generic fibre
  `numberFieldModelGenericFiber K S M = M ×_{Spec 𝓞_{K,S}} Spec K` to `X`;
- an abelian scheme `B` over `M`;

such that the base change of `B` along the composite

`X ⟶ M ×_{Spec 𝓞_{K,S}} Spec K ⟶ M`

of `e⁻¹` with the first projection is isomorphic to `A` as an abelian scheme over `X`,
that is, by an isomorphism of commutative group schemes over `X`.

## Lean conventions

- `numberFieldModelGenericFiber K S M` (module `Langlands.Global.AdelicGenericFiberPoints`)
  is `Over.pullback φ` applied to `M`, where `φ = Spec.map` of the inclusion of the
  subring `𝓞_{K,S}` into `K`. Its underlying scheme is `pullback M.hom φ`, so the map from
  the generic fibre to `M.left` is `pullback.fst M.hom φ`, and the map displayed above is
  `e.inv.left ≫ pullback.fst M.hom φ`.
- `Langlands.AbelianScheme.baseChange f` is the base-change functor on abelian schemes
  (module `Langlands.AbelianScheme.Basic`), given by the scheme pullback with its induced
  group operations. Morphisms of abelian schemes are homomorphisms of the underlying
  commutative group schemes, so `Nonempty (… ≅ A)` asserts an isomorphism of group
  schemes over `X`, not only of schemes.
- Smooth is `Smooth` (in particular locally of finite presentation) and proper is
  `IsProper` of the structure morphism. No connectedness, projectivity or nonemptiness
  of `X` is assumed, and `S` may be empty in the conclusion.

## Source and why the statement holds

This is the standard spreading-out of finitely presented data over the inverse limit
`Spec K = lim_S Spec 𝓞_{K,S}`, taken over the finite sets `S` of finite places ordered by
inclusion; the transition morphisms are affine, since every `𝓞_{K,S}` is a localization of
`𝓞_K` and `K` is the union of the `𝓞_{K,S}`. The sources are:

- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique IV, troisième
  partie*, Publ. Math. IHÉS 28 (1966) (`ega-iv3-grothendieck-dieudonne-1966`):
  Théorème 8.8.2(i)–(ii) (printed pp. 28–29), which gives a finitely presented model of
  `X`, of the finitely presented `X`-scheme underlying `A`, and of the group law, unit and
  inverse morphisms, and makes the identities they satisfy (associativity, unit, inverse,
  commutativity) hold over some `𝓞_{K,S}`; Corollaire 8.8.2.5 (printed p. 32), the
  descent of isomorphisms, used for the isomorphisms with `X` and `A` at the generic
  fibre; Théorème 8.10.5(xii) (printed pp. 37–38, the properness clause on p. 38), which
  makes the model of `X` and the model of the structure morphism of `A` proper after
  enlarging `S`; and Théorème 9.7.7(ii) (printed p. 79), applied to the model of the
  structure morphism of `A` over the model of `X`.
  By 9.7.7(ii), the set of points of the model of `X` over which the fibre of the model of
  `A` is geometrically connected is locally constructible; the model of `X` is
  quasi-compact, so its complement, the bad locus, is constructible. Every point of the
  model of `X` lying over the generic point of `Spec 𝓞_{K,S}` is a point of the generic
  fibre `X`, and the fibre of the model of `A` there is the fibre of `A → X`, which is
  geometrically connected; so the bad locus contains no point over the generic point.
  By Chevalley's constructibility theorem its image in `Spec 𝓞_{K,S}` is constructible,
  and a constructible subset of this one-dimensional Noetherian irreducible scheme that
  misses the generic point is a finite set of closed points. Removing these points
  (enlarging `S`) makes every fibre of the model of `A` geometrically connected. No
  connectedness of the generic fibre `X` itself is used or claimed.
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique IV, quatrième
  partie*, Publ. Math. IHÉS 32 (1967) (`grothendieck-dieudonne-ega-iv4-1967`):
  Proposition 17.7.8 (printed p. 75), which makes the model of `X` and the model of the
  structure morphism of `A` smooth after enlarging `S`.

The statement combines these results into one assertion about the Library's number-field
models; it is not stated in this form in the sources. The Library's spreading results for
schemes over number fields (`Langlands.Global.numberFieldSpreadSeparatedExistence` and the
eventual-property statements in `Langlands.Global`) follow Brian Conrad, *Weil and
Grothendieck approaches to adelic points* (2011), Theorem 3.4 and Remark 3.5
(`conrad-2011-weil-grothendieck-adelic-points`), which is the same limit argument.

## Use

The statement provides, for a smooth proper variety over a number field carrying an
abelian scheme, one integral model over a ring of `S`-integers on which the abelian scheme
extends. At places outside `S` whose residue characteristic is prime to `n`, the
`n`-torsion of the extended abelian scheme is then finite étale over the model; this is
the input for controlling the monodromy of torsion covers uniformly in `n`.
