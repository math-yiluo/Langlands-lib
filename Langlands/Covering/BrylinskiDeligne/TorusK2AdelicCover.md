# The adelic cover of a split torus and the cover by \(K_2\) of the base field

Let \(F\) be a field, \(T\) a split torus over \(F\) with cocharacter lattice
\(Y\) and \(D\) an integral bilinear form on \(Y\). The tensor-symbol
construction of `Langlands.GroupScheme.Torus.TensorSymbol`, applied to the
universal symbol \(\{\ ,\ \}\colon F^\times\times F^\times\to K_2(F)\) of
`Langlands.KTheory.MilnorK2`, gives the central extension

\[
  1\to K_2(F)\to\widetilde T\to T(F)\to 1 ,\qquad
  c_D(y(a),z(b))=\{a,b\}^{D(y,z)} .
\]

This module relates it to the adelic cover of
`Langlands.Covering.BrylinskiDeligne.TorusAdelicCover` for a family of fields
\(F_v\) receiving homomorphisms \(f_v\colon F\to F_v\) and carrying Steinberg
symbols \(s_v\colon F_v^\times\times F_v^\times\to A_v\), split tori \(T_v\)
over \(F_v\) with forms \(D_v\), and homomorphisms \(e_v\colon Y\to Y_v\) of
cocharacter lattices with \(D_v(e_vy,e_vz)=D(y,z)\). Each \(s_v\) pulls back
to a Steinberg symbol on \(F\), hence gives a homomorphism
\(K_2(F)\to A_v\); together with \(f_v\) and \(e_v\) it gives a homomorphism
from \(\widetilde T\) to the cover of \(T_v(F_v)\) attached to \(s_v\) and
\(D_v\). Suppose that almost all \(s_v\) are trivial on chosen subgroups
\(U_v\le F_v^\times\), that every element of \(F^\times\) maps into \(U_v\)
for almost all \(v\), and that the symbols satisfy a product formula on pairs
of elements of \(F^\times\). Then the adelic cover splits canonically over
\(T(F)\), over the diagonal image of \(T(F)\) in the restricted product. The
splitting is injective as soon as, at one index \(v_0\), every integral linear
form on \(Y\) is the composite of a linear form on \(Y_{v_0}\) with
\(e_{v_0}\).

The sources are Brylinski–Deligne, *Central extensions of reductive groups by
\(K_2\)*, Publ. Math. IHÉS 94 (2001), §10.4 and §10.7, printed pp. 70–72, and
M. H. Weissman, *Covers of tori over local and global fields*, Amer. J. Math.
138 (2016), Section 4 (pp. 1557–1558). For a global field \(F\), a linear
algebraic group \(G\) over \(F\) and a multiplicative \(K_2\)-torsor on \(G\),
Brylinski–Deligne construct in (10.4.3) a central extension of \(G(\mathbb A)\)
by \(\mu\) split canonically over \(G(F)\). They do not build it on
\(G(\mathbb A)\) directly. For a large finite set \(S_1\) of closed points of
\(X\), the spectrum of the ring of integers or the curve of \(F\), and \(S\)
the union of \(S_1\) and the infinite places, (10.7.1) is a central
extension \(E_1\) of \(G(X-S_1)\) by \(H^0(X-S_1,K_2)\). It maps to the local
central extensions (10.7.2) of \(G(F_v)\) by \(\mu_v\), and, outside \(S_1\),
to a lifting of \(G(\mathcal O_v)\). The product (10.7.3) maps the kernel
\(H^0(X-S_1,K_2)\) to \(\prod_{v\in S}\mu_v\); this map, "composed with the
reciprocity map \(\prod\zeta_v^{[\mu_v:\mu]}\) with values in \(\mu\),
vanishes". This gives (10.7.4): a lift of \(G(X-S_1)\) to the pushout by
\(\mu\) of the extension of
\(\prod_{v\in S}G(F_v)\times\prod_{v\notin S_1}G(\mathcal O_v)\). The diagram
(10.4.3), with its splitting over \(G(F)\), is the inductive limit of the
diagrams (10.7.4) as \(S_1\) grows.

This module carries out the algebraic part of that argument for a split torus,
in one step. The global extension is the tensor-symbol extension of \(T(F)\) by
\(K_2(F)\) itself, in place of the extensions of \(G(X-S_1)\) by
\(H^0(X-S_1,K_2)\). The local data are the covers attached to \(s_v\), with the
subgroups \(U_v\) in place of the local integral points. The vanishing of the
kernel map followed by \(\prod_v m_v\) is the product formula on \(K_2(F)\),
deduced from the product formula on symbols. The lift is defined on all of
\(T(F)\), with values in the cover of the restricted product of
`TorusAdelicCover`, which plays the role of the inductive limit.

## What is assumed

No local or global field, valuation, topology or Hilbert symbol occurs.

* The fields \(F_v\), the split tori \(T_v\) over them, the forms \(D_v\), the
  commutative groups \(A_v\) and the Steinberg symbols \(s_v\) with values in
  \(A_v\) are arbitrary data indexed by a type, with ring homomorphisms
  \(f_v\colon F\to F_v\) and homomorphisms \(e_v\colon Y\to Y_v\) of
  cocharacter lattices such that \(D_v(e_vy,e_vz)=D(y,z)\) (`hD`). The torus
  \(T_v\) is not constructed as a base change of \(T\).
* \(U_v\le F_v^\times\) are subgroups, with \(s_v\) trivial on \(U_v\times U_v\)
  for almost all \(v\) (`hU`), and every \(a\in F^\times\) has
  \(f_v(a)\in U_v\) for almost all \(v\) (`hf`).
* \(m_v\colon A_v\to C\) are homomorphisms to a commutative group, and the
  product formula on symbols is the hypothesis `hrec`:
  \(\prod_v m_v\bigl(s_v(f_va,f_vb)\bigr)=1\) for all \(a,b\in F^\times\).

For a global field \(F\) one has in mind the convention of Brylinski–Deligne
§10.4: the completions \(F_v\) and \(C=\mu\), the group of roots of unity of
\(F\). At a noncomplex place \(v\), \(A_v=\mu_v\) is the group of roots of
unity of \(F_v\), \(s_v\) is the Hilbert symbol with values in \(\mu_v\) and
\(m_v(\zeta)=\zeta^{[\mu_v:\mu]}\). At a complex place, \(A_v=\mu_v\) is the
trivial group, \(s_v\) is the trivial symbol and \(m_v\) is the unique
homomorphism to \(\mu\). The subgroups \(U_v\) are the units of the local
rings of integers at the nonarchimedean places, and arbitrary subgroups at the
finitely many archimedean places. The hypothesis `hrec` is then the
reciprocity law (Brylinski–Deligne (10.4.1)). This module does not verify the
hypotheses in that case.

## Steinberg symbols and \(K_2\)

The pullback `SteinbergSymbol.comap f s` of a Steinberg symbol \(s\) on a field
\(G\) along a ring homomorphism \(f\colon F\to G\), the symbol
\((a,b)\mapsto s(f\,a,f\,b)\) on \(F\), is taken from
`Langlands.KTheory.MilnorK2Map`. In the namespace `Langlands.KTheory`, this
module adds:

* `MilnorK2.closure_range_symbol`: the group \(K_2(F)\) is generated by the
  symbols \(\{a,b\}\).

## Coordinates on the points of a split torus

In the namespace `Langlands.GroupScheme.TorusSymbol`, for a split torus \(T\)
over \(F\):

* `cocharacterPoint_sum`: \((\sum_i y_i)(a)=\prod_i y_i(a)\) for a finite
  family of cocharacters.
* `cocharacterCoordinate hT χ : T(F) →* Fˣ`, for an integral linear form
  \(\chi\) on \(Y\), is the homomorphism with \(y(a)\mapsto a^{\chi(y)}\)
  (`cocharacterCoordinate_cocharacterPoint`). It is the composite of the inverse
  of `unitsTensorPointEquiv hT` \(\colon F^\times\otimes Y\simeq T(F)\) with the
  map \(a\otimes y\mapsto a^{\chi(y)}\).
* `prod_cocharacterPoint_cocharacterCoordinate`: for a basis \((b_i)\) of
  \(Y\) with coordinate forms \(b_i^*\), every \(x\in T(F)\) satisfies
  \(x=\prod_i b_i\bigl(b_i^*(x)\bigr)\), where \(b_i^*(x)\) is the coordinate of
  \(x\) attached to \(b_i^*\).
* `eq_one_of_cocharacterCoordinate_eq_one`: a point all of whose coordinates
  are \(1\) is \(1\).
* `eq_of_forall_cocharacterCoordinate_eq`: the coordinates separate points:
  two points with the same coordinate for every integral linear form on \(Y\)
  are equal.
* `cocharacterCoordinate_pointMap`: for a second field \(F'\) with split torus
  \(T'\), a homomorphism \(j\colon F^\times\to F'^\times\), a homomorphism
  \(e\colon Y\to Y'\) and the change of field
  \(\psi=\) `pointMap j e hT` \(\colon T(F)\to T'(F')\), the coordinate of
  \(\psi(x)\) attached to a form \(\chi'\) on \(Y'\) is \(j\) of the coordinate
  of \(x\) attached to \(\chi'\circ e\).
* `pointMap_injective`: \(\psi\) is injective when \(j\) is injective and every
  integral linear form on \(Y\) is of the form \(\chi'\circ e\).
* `pointMap_injective_of_linearEquiv`: in particular \(\psi\) is injective when
  \(j\) is injective and \(e\) is an isomorphism.

## The local symbol maps and the product formula on \(K_2(F)\)

In the namespace `Langlands.Covering.BrylinskiDeligne`, with the data of the
family as above:

* `localSymbolMap s f v : K₂(F) →* A v` is the homomorphism induced by the
  pullback of \(s_v\) along \(f_v\); it sends \(\{a,b\}\) to
  \(s_v(f_va,f_vb)\) (`localSymbolMap_symbol`). `toPairing_units_map` is the
  same statement for the curried pairings, in the form in which
  `TorusAdelicCover` asks for it.
* `localSymbolMap_eq_lift_comp_map`: the local symbol map at \(v\) is the
  change of field `MilnorK2.map (f v)` \(\colon K_2(F)\to K_2(F_v)\) of
  `Langlands.KTheory.MilnorK2Map` followed by `MilnorK2.lift (s v)`
  \(\colon K_2(F_v)\to A_v\).
* `eventually_localSymbolMap_eq_one`: under `hU` and `hf`, every
  \(\alpha\in K_2(F)\) has trivial image in \(A_v\) for almost all \(v\).
* `finprod_localSymbolMap_eq_one`: under `hU`, `hf` and `hrec`, every
  \(\alpha\in K_2(F)\) satisfies
  \(\prod_v m_v(\text{localSymbolMap}_v(\alpha))=1\).

## The splitting

* `torusK2AdelicRationalLift hTv Dv s U m hU hT D f e hD hf hrec :
  T(F) →* TorusAdelicCover …` uses the compatibility `hD` of the forms, the
  cofinite hypotheses `hU` and `hf` and the product formula `hrec`. It is
  `torusAdelicRationalLift` for the pairing \(\{\ ,\ \}\) on \(F^\times\) with
  values in \(K_2(F)\), the homomorphisms \(F^\times\to F_v^\times\) induced by
  \(f_v\), the homomorphisms \(e_v\) and the local symbol maps. The adelic cover
  is `TorusAdelicCover hTv Dv (fun v => (s v).toPairing) U m hU`, a central
  extension by \(C\) of the restricted product of the groups \(T_v(F_v)\)
  relative to the subgroups generated by the cocharacter values on \(U_v\).
* `torusAdelicCoverExtension_rightHom_k2RationalLift`: the lift of \(x\) lies
  over the diagonal image `torusAdelicDiagonal` of \(x\) in the restricted
  product.
* `torusK2AdelicRationalLift_projection`: for \(t\) in the cover
  \(\widetilde T\) of \(T(F)\) by \(K_2(F)\), the lift of the image of \(t\) in
  \(T(F)\) is the image of \(t\) under the diagonal map
  \(\widetilde T\to\) `TorusAdelicCover`, \(t\mapsto\) the class of the family
  of the images of \(t\) in the local covers. So the diagonal map factors
  through \(T(F)\): it kills \(K_2(F)\).
* `torusK2AdelicRationalLift_injective`: if at one index \(v_0\) every integral
  linear form on \(Y\) is of the form \(\chi'\circ e_{v_0}\), the lift is
  injective.

## Proofs

`MilnorK2.closure_range_symbol`: \(K_2(F)\) is a quotient of
\(F^\times\otimes_{\mathbb Z}F^\times\) (`MilnorK2.ofTensor_surjective`), the
pure tensor \(a\otimes b\) maps to \(\{a,b\}\), and the tensor product is
generated additively by the pure tensors (`TensorProduct.inductionOn`).

`prod_cocharacterPoint_cocharacterCoordinate`: both sides are homomorphisms in
\(x\), and \(T(F)\) is generated by the points \(y(a)\)
(`closure_cocharacterPoint_eq_top`). On \(x=y(a)\) the left side is
\(\prod_i b_i\bigl(a^{b_i^*(y)}\bigr)=\prod_i(b_i^*(y)\,b_i)(a)
=\bigl(\sum_i b_i^*(y)\,b_i\bigr)(a)=y(a)\). The separation statement follows
with a basis of \(Y\), which is free of finite rank because \(T\) is split;
for two points \(x,x'\) it is applied to \(x/x'\).
`cocharacterCoordinate_pointMap` is checked on the generators \(y(a)\), where
both sides are \(j(a)^{\chi'(e\,y)}\). For `pointMap_injective`, if
\(\psi(x)=1\) and \(\chi=\chi'\circ e\), then \(j\) of the coordinate of \(x\)
attached to \(\chi\) is the coordinate of \(\psi(x)=1\) attached to \(\chi'\),
so that coordinate of \(x\) is \(1\) by the injectivity of \(j\); hence
\(x=1\).

`localSymbolMap_eq_lift_comp_map`: both sides are homomorphisms out of
\(K_2(F)\) with the value \(s_v(f_va,f_vb)\) on \(\{a,b\}\), so they agree
by `MilnorK2.hom_ext` of `Langlands.KTheory.MilnorK2Laws`.

`eventually_localSymbolMap_eq_one` and `finprod_localSymbolMap_eq_one` are
`eventually_eq_one_of_pairing_compatibility` and `finprod_eq_one_of_symbols` of
`TorusAdelicCover`, applied with `MilnorK2.closure_range_symbol`: the two
statements on all of \(K_2(F)\) follow from the statements on symbols. For the
first, a symbol \(\{a,b\}\) has local image \(s_v(f_v a, f_v b)\), which is
\(1\) at almost all \(v\) by `hU` and `hf`. For the second, the finiteness
of the support on symbols is the first statement, and the product formula on
symbols is `hrec`.

The statements on the splitting are those of `TorusAdelicCover` and of
`Langlands.Covering.AdelicCover` (`adelicCoverRationalLift_rightHom` for the
factorization of the diagonal map) for these data. For the injectivity, a point
\(x\) with trivial lift has \(\psi_v(x)=1\) for all \(v\), in particular for
\(v_0\), where \(\psi_{v_0}\) is injective by `pointMap_injective`, a
homomorphism of fields being injective on units.
