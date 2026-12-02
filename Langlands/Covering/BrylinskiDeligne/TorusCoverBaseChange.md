# Change of field for the covers of the points of a split torus

Let \(K/F\) be an extension of fields (a field \(K\) with an \(F\)-algebra
structure, in the same universe as \(F\)) and \(T\) a split torus over \(F\)
with cocharacter lattice \(Y\). This module constructs the change of field

\[
  \widetilde{T(F)}\longrightarrow\widetilde{T_K(K)}
\]

between the tensor-symbol covers of `Langlands.GroupScheme.Torus.TensorSymbol`
of the points of \(T\) and of its base change \(T_K\), lying over the scalar
extension \(T(F)\to T_K(K)\) of rational points. For the universal symbols it
is a homomorphism from the cover of \(T(F)\) by \(K_2(F)\) of
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover` to the cover of \(T_K(K)\)
by \(K_2(K)\), restricting on the kernels to the homomorphism
\(K_2(F)\to K_2(K)\) of `Langlands.KTheory.MilnorK2Map`.

The source is Brylinski–Deligne, *Central extensions of reductive groups by
\(K_2\)*, Publ. Math. IHÉS 94 (2001). A central extension of \(T\) by \(K_2\)
gives a central extension of \(T(k')\) by \(K_2(k')\) for every field \(k'\)
over \(k\), functorially in \(k'\) (Introduction, printed p. 6: the central
extensions of \(G(k)\) by \(K_2(k)\) classified there are those which,
"roughly speaking, are functorial in \(k\)", and their functoriality in \(G\)
and \(k\) is determined). For a split torus, a bilinear form \(C\) on \(Y\),
viewed in \(X\otimes X\), defines by (3.9.3) the 2-cocycle
\(x_1\otimes x_2\mapsto\{\mathrm{pr}_1^*x_1,\mathrm{pr}_2^*x_2\}\), and every
multiplicative \(K_2\)-torsor on \(T\) is given by such a cocycle (§3.9–3.10,
printed pp. 30–31). Its value at a pair of points \((y(a),z(b))\) is
\(\{a,b\}^{C(y,z)}\), over \(k\) and over every \(k'\) alike. Here the two
covers are built separately from that formula over \(F\) and over \(K\), and
the map between them is constructed from the formula; no extension of the
scheme \(T\) by the sheaf \(K_2\) occurs.

## What is assumed

Only an extension of fields \(K/F\) in one universe and a split torus over
\(F\). No topology, valuation, local or global field occurs, and \(K/F\) is
not required to be algebraic, finite or separable. In the general statement
the pairings \(h\) on \(F^\times\) and \(h'\) on \(K^\times\) with values in
commutative groups \(A\), \(A'\) and the homomorphism
\(\theta\colon A\to A'\) are arbitrary, subject to the compatibility
\(h'(a,b)=\theta(h(a,b))\) for \(a,b\in F^\times\) (`hθ`).

## The base change of the torus, its cocharacters and forms

In the namespace `Langlands.GroupScheme.TorusSymbol`:

* `baseChangeTorus F K T` is the base change of the commutative group scheme
  \(T\) over \(\operatorname{Spec}F\) along
  \(\operatorname{Spec}K\to\operatorname{Spec}F\)
  (`CommGroupScheme.baseChange (algebraBaseMap F K)`).
  `isSplitTorus_baseChangeTorus`: it is a split torus when \(T\) is
  (`IsSplitTorus.baseChange`).
* `cocharacterBaseChange K hT : Y ≃ₗ[ℤ] Y_K` is the identification of the
  cocharacter lattice of a split torus with that of its base change, sending a
  cocharacter to its base change (`cocharacterBaseChange_apply`). It is
  `cocharacterLattice.baseChangeEquiv` of
  `Langlands.GroupScheme.Torus.SplitLatticeBaseChange` as a \(\mathbb Z\)-linear
  equivalence.
* `baseChangeForm K hT D` is the bilinear form \(D_K\) on \(Y_K\) obtained from
  a bilinear form \(D\) on \(Y\) through that identification:
  \(D_K(y_K,z_K)=D(y,z)\) (`baseChangeForm_apply`,
  `baseChangeForm_cocharacterBaseChange`).

## The change of field on points

* `pointBaseChange K hT : T(F) →* T_K(K)` is the homomorphism with
  \(y(a)\mapsto y_K(a)\) for a cocharacter \(y\) and \(a\in F^\times\)
  (`pointBaseChange_cocharacterPoint`), where \(a\) on the right is the image of
  \(a\) in \(K^\times\). It is `TorusSymbol.pointMap` of
  `Langlands.Covering.BrylinskiDeligne.TorusCoverMaps` for
  \(F^\times\to K^\times\) and `cocharacterBaseChange`.
* `pointBaseChange_eq_rationalExtend` (pointwise: `pointBaseChange_apply`): this
  homomorphism is the scalar extension of rational points
  `GaloisPointComparison.rationalExtend F K T` of
  `Langlands.GroupScheme.GaloisPointRational`, which sends an \(F\)-point
  \(\operatorname{Spec}F\to T\) to its base change
  \(\operatorname{Spec}K\to T_K\). So the map defined on generators is the
  geometric one.
* `pointBaseChange_injective`: it is injective.

## The change of field on the tensor-symbol cover

For a bilinear form \(D\) on \(Y\), pairings \(h\), \(h'\) and \(\theta\) with
`hθ` as above:

* `extensionBaseChange K hT D h h' θ hθ` is the homomorphism from
  `Extension hT D h`, the central extension of \(T(F)\) by \(A\) with cocycle
  \(h(a,b)^{D(y,z)}\) on \((y(a),z(b))\), to the central extension of
  \(T_K(K)\) by \(A'\) attached to \(D_K\) and \(h'\). In the coordinates
  \(A\times T(F)\) of the cocycle extension it is
  \((\alpha,x)\mapsto(\theta\alpha,x_K)\).
* `extensionBaseChange_inclusion`: on the kernels it is \(\theta\).
* `projection_extensionBaseChange`: it lies over the scalar extension
  `rationalExtend F K T` of rational points.
* `extensionBaseChange_sectionMap`: it carries the distinguished section
  \(x\mapsto(1,x)\) of the cover of \(T(F)\) to the distinguished section of
  the cover of \(T_K(K)\).
* `extensionBaseChange_injective`: it is injective when \(\theta\) is.

## The covers by \(K_2\)

In the namespace `Langlands.Covering.BrylinskiDeligne.TorusK2Cover`, for a
quadratic form \(Q\) on \(Y\) and a bisector \(D\) of \(Q\) (a bilinear form
with \(D(y,y)=Q(y)\)):

* `baseChangeQuadraticForm K hT Q` is the quadratic form \(Q_K\) on \(Y_K\)
  with \(Q_K(y_K)=Q(y)\) (`baseChangeQuadraticForm_cocharacterBaseChange`), and
  `baseChangeBisector K hT D` is the bisector of \(Q_K\) with form \(D_K\)
  (`baseChangeBisector_form`).
* `baseChange K hT D` is the homomorphism from the bisector cover of \(T(F)\)
  by \(K_2(F)\) to the bisector cover of \(T_K(K)\) by \(K_2(K)\) for the base
  change of the bisector. It is `extensionBaseChange` for the universal symbols
  of \(F\) and of \(K\) and \(\theta=\) `MilnorK2.map (algebraMap F K)`; the
  compatibility `hθ` is \(\{a,b\}_F\mapsto\{a,b\}_K\) and holds by definition.
* `baseChange_inl`: on the kernels it is the homomorphism
  \(K_2(F)\to K_2(K)\).
* `rightHom_baseChange`: it lies over the scalar extension
  \(T(F)\to T_K(K)\) of rational points.
* `baseChange_sectionMap`: it carries the distinguished section to the
  distinguished section.

The module does not state that `baseChange` is injective: `MilnorK2.map` of a
field extension need not be injective, and no injectivity of it is used or
proved here.

## Proofs

`pointBaseChange_eq_rationalExtend`: both sides are homomorphisms on \(T(F)\),
which is generated by the points \(y(a)\) (`closure_cocharacterPoint_eq_top`).
On \(y(a)\) the left side is \(y_K(a)\) by definition, and the right side is
\(y_K(a)\) by `rationalExtend_cocharacterPoints` of
`Langlands.Geometry.Building.DescendedApartmentLinearPart`: the scalar
extension of the value of a cocharacter at \(a\) is the value of the base
changed cocharacter at the image of \(a\).

`pointBaseChange_injective` is `pointMap_injective_of_linearEquiv` of
`Langlands.Covering.BrylinskiDeligne.TorusK2AdelicCover`: the homomorphism
\(F^\times\to K^\times\) is injective because a homomorphism of fields is, and
`cocharacterBaseChange` is an isomorphism.

`extensionBaseChange` is `TorusSymbol.extensionMap` of
`Langlands.Covering.BrylinskiDeligne.TorusCoverMaps`, whose two hypotheses
are the compatibility \(D_K(y_K,z_K)=D(y,z)\) of the forms
(`baseChangeForm_cocharacterBaseChange`) and `hθ`. The statement on the
kernel is `extensionMap_inclusion`. The projection of the image of \(t\) is
by definition the image of the projection of \(t\) under `pointBaseChange`
(`projection_extensionMap`), and `pointBaseChange_apply` identifies it with
the scalar extension. For the section, the image of \((1,x)\) has first
component \(\theta(1)=1\) (`extensionMap_left`) and second component the
image of \(x\). For the injectivity, two elements with the same image have
first components with the same image under \(\theta\) and second components
with the same image under `pointBaseChange`, and both maps are injective.

The statements on the covers by \(K_2\) are those on the tensor-symbol covers
for the universal symbols.
