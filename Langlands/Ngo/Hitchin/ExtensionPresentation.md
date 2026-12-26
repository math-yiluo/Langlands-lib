# Extending a smooth presentation of bundles along a smooth surjection

`Langlands.Ngo.Hitchin.ExtensionPresentationStatement.{u}` is a proposition. This module
states it and does not prove it.

## The statement

Let `k : Type u` be a field and `X : Over (Spec (.of k))` with
`SmoothOfRelativeDimension 1 X.hom` and `IsProper X.hom`, a proper smooth curve over `k`.
Let `J` and `K` be commutative group schemes over `X.left`, both affine and smooth, and
let `i : J ⟶ K` be a homomorphism whose underlying morphism of schemes
`(CommGroupScheme.groupHom i).hom.hom.left` is smooth and surjective. Write `i_U` for the
pull back of `i` to the curve family `family X U = U ×_k X`, that is
`(GroupScheme.baseChange (family X U).hom).map (CommGroupScheme.groupHom i)`. Assume
geometric lifting: for every algebraically closed field `Ω : Type u` and every
`c : Spec Ω ⟶ Spec k`, every `R : Bun X K.toGrp (Over.mk c)` (a `K`-torsor on `X_Ω`) admits
some `P : Bun X J.toGrp (Over.mk c)` and an `i`-equivariant map `FppfTorsor.Along i_Ω P R`.

The conclusion: for every scheme `U` over `Spec k`, every `J`-torsor `P` and `K`-torsor
`Q` on `U ×_k X` with an equivariant map `Along i_U P Q`, if the object of
`bunStack X J.toGrp` given by `P` (through `bunStackEquivalence`) is a smooth surjective
presentation in the sense of `Langlands.AlgebraicGeometry.Stacks.IsSmoothSurjectivePresentation`,
then so is the object of `bunStack X K.toGrp` given by `Q`. That is, if every point fibre of
`P` (pairs of a map to `U` and an isomorphism of pulled back `J`-torsors) is represented
by a scheme smooth and surjective over the test scheme, the same holds for `Q`.

## Mathematical justification

Write `Bun_J` and `Bun_K` for the two stacks over `k`, `C` for the kernel of `i`, and
`U → Bun_J` for the map given by `P`. The map given by `Q` is the composite
`U → Bun_J → Bun_K`, where the second map extends the structure group along `i`
(`Along` identifies `Q` with the extension of `P`).

* Representability. For a family `η` of `K`-torsors on `X_T` the point fibre of `Q` is the
  scheme of isomorphisms `Isom(Q, η)` over `U ×_k T`, viewed over `T`. A twisted form of
  the affine group `K` is affine over the curve family, and a proper smooth curve over a
  field is projective. So sections over the projective family `X_{U×T} → U × T` are
  represented by an open subscheme of a Hilbert scheme (Grothendieck, *Fondements de la
  géométrie algébrique*, Hilbert schemes and the Hom scheme).
* Smoothness. Extension of structure group `Bun_J → Bun_K` is smooth. Both stacks are
  locally of finite presentation, since `J` and `K` are smooth affine and `X` is proper of
  finite presentation. The obstruction to lifting a reduction to `J` of a `K`-torsor over a
  square-zero thickening lies in `H²(X_{T₀}, Lie(C) ⊗ I)`, a coherent cohomology group on
  a family of curves over an affine base, hence zero. Here `C` is smooth because `i` is smooth.
  The map `U → Bun_J` is smooth by hypothesis, so the composite is smooth.
* Surjectivity. A point of `T` with residue field `L` maps to some `K`-torsor on `X_L`.
  Over an algebraic closure `Ω` of `L` it comes from a `J`-torsor by the geometric lifting
  hypothesis, and the presentation `P` gives a point of `U` over a field extension
  of `Ω` with an isomorphism to that `J`-torsor. Extending it along `i` gives a point of the
  point fibre of `Q`.

## Use

This is a derived step towards `InducedReductionAtlasArbitraryOrderStatement` (module
`Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrder`). There `i` is the norm onto
the neutral fixed group or the sum of the differences onto the neutral norm kernel of
`PowerCoordinates.NeutralNorm`. A `ReductionAtlas` needs a chart of the target stack
that carries a lift to the source. Extending a chart of the source along `i` gives such
a chart, and this statement says it is a presentation of the target. The smoothness of
the extension of structure group over a curve uses the deformation argument of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.3.5. That proposition proves the
Picard stack of a smooth commutative group scheme over a family of curves smooth, from
the vanishing of `H²` of coherent sheaves on curves.
