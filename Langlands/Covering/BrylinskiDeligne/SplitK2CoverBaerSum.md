# Baer sums of the covers of a split reductive group by \(K_2\)

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverBaerSum` shows
that the Baer sum of two of the covers described in
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover` is again such a cover, for
the sum of the invariants. On the torus the comparison is an explicit
isomorphism of cocycle extensions. Everything in the module is defined or
proved; it states no open proposition.

## Source

Brylinski and Deligne classify the multiplicative \(K_2\)-torsors on a split
torus \(T\) over a base \(S\) that is regular of finite type over a field. By
their Theorem 3.16 the construction of their §3.15 is an equivalence of
commutative Picard categories from these torsors to the category of pairs
\((Q,\mathcal E)\), where \(Q\) is a quadratic form on the sheaf \(Y\) of
cocharacters and \(\mathcal E\) is a central extension of \(Y\) by the sheaf
\(\mathcal O_S^\times\) whose commutator is
\((y,z)\mapsto(-1)^{B(y,z)}\), with \(B\) the bilinear form associated to
\(Q\), as in (3.11.1) (Brylinski–Deligne, *Central extensions of reductive
groups by \(K_2\)*, Publ. Math. IHÉS 94 (2001), literature ID
`brylinski-deligne-2001-central-extensions`: Theorem 3.16 on printed p. 33,
PDF p. 29; (3.11.1) on printed p. 32, PDF p. 28). The commutator condition
restricts which pairs occur. For example, \(Q(m,n)=mn\) on \(\mathbb Z^2\)
together with the split extension of \(\mathbb Z^2\) by \(\mathbb Q^\times\)
is not such a pair, since the commutator of the two basis vectors must be
\(-1\).

Gan and Gao recall that the Baer sum makes the central extensions of \(G\)
by \(K_2\) a commutative Picard category (§2.1). For a split torus \(T\)
over a field \(F\) (Proposition 2.1 in §2.2), they state the classification
with pairs \((Q,\mathcal E)\). Here \(Q\) is a \(\mathbb Z\)-valued
quadratic form on \(Y\) with polarization
\(B_Q(y_1,y_2)=Q(y_1+y_2)-Q(y_1)-Q(y_2)\), and \(\mathcal E\) is a central
extension \(1\to F^\times\to\mathcal E\to Y\to 1\) with commutator
\([y_1,y_2]=(-1)^{B_Q(y_1,y_2)}\). The Picard structure is
\((Q,\mathcal E)+(Q',\mathcal E')=(Q+Q',\text{Baer sum of }\mathcal E\text{ and
}\mathcal E')\) (Gan–Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), literature ID
`gan-gao-2018-langlands-weissman-program`, both on printed p. 196, PDF
p. 214 of the volume).

The module proves the corresponding statements for the groups of rational
points and the explicit covers of the Library: the Baer sum of the bisector
covers of \(D_1\) and \(D_2\) is the bisector cover of \(D_1+D_2\), and the
Baer sum of covers of \(G(k)\) with bisector data \((D_1,\eta_1)\) and
\((D_2,\eta_2)\) is a cover with bisector datum \((D_1+D_2,\eta_1\eta_2)\),
whose quadratic form is \(Q_1+Q_2\). It does not treat multiplicative
\(K_2\)-torsors on the group schemes, and it does not compare the Baer sum
with other covers for the summed datum.

## Sums of invariants

- `Bisector.add D₁ D₂`: for bisectors \(D_1\) of \(Q_1\) and \(D_2\) of
  \(Q_2\) on an additive commutative group \(Y\), the bilinear form
  \(D_1+D_2\) (`Bisector.add_form`) is a bisector of \(Q_1+Q_2\), since
  \((D_1+D_2)(y,y)=Q_1(y)+Q_2(y)\).
- `instance : Add (WeylInvariantQuadraticForm p)`: the pointwise sum of two
  Weyl-invariant integral quadratic forms on the cocharacters of the pinned
  torus is Weyl-invariant (`WeylInvariantQuadraticForm.add_form`).
- `BisectorDatum.add δ₁ δ₂ : BisectorDatum p (Q₁ + Q₂)`: the bisector datum
  with bisector `δ₁.bisector.add δ₂.bisector` and the pointwise product
  \(\eta_1\eta_2\) of the homomorphisms from the coroot lattice to
  \(k^\times\) (`BisectorDatum.add_bisector`, `BisectorDatum.add_eta`).

## The tensor symbol of a sum of forms

Here \(T\) is a split torus over a field \(F\) (`hT : IsSplitTorus T.toGrp`)
and \(y(a)\) is `cocharacterPoint y a`, the value of the cocharacter \(y\) at
\(a\in F^\times\).

- `TorusSymbol.cocharacterPoint_induction`: a property of points of \(T(F)\)
  that holds at every \(y(a)\) and is stable under products holds at every
  point. The proof transports the point to \(F^\times\otimes Y\) by
  `unitsTensorPointEquiv` and uses induction on tensors.
- `TorusSymbol.symbol_add_form`: for bilinear forms \(D_1,D_2\) and a pairing
  \(h:F^\times\times F^\times\to A\) into a commutative group, the tensor
  symbol satisfies
  \(c_{D_1+D_2}(x,z)=c_{D_1}(x,z)\,c_{D_2}(x,z)\). Both sides are
  multiplicative in each variable, and at \((y(a),y'(b))\) both are
  \(h(a,b)^{D_1(y,y')+D_2(y,y')}\) (`TorusSymbol.symbol_cocharacterPoint`).

## The bisector cover of a sum of bisectors

For a bisector \(D\), the bisector cover \(E_D\)
(`TorusK2Cover.Extension hT D`, module
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover`) is
\(K_2(F)\times T(F)\) with product
\((a,x)(b,z)=(ab\,c_D(x,z),xz)\), where \(c_D\) is the tensor symbol of \(D\)
for the Milnor symbol (`TorusK2Cover.cocycle`).

- `TorusK2Cover.cocycle_add`: \(c_{D_1+D_2}=c_{D_1}c_{D_2}\).
- `TorusK2Cover.BaerSumCover hT D₁ D₂` is the Baer sum of
  \(E_{D_1}\) and \(E_{D_2}\) (module `Langlands.GroupTheory.ExtensionBaerSum`):
  the pairs \((e_1,e_2)\) over the same point of \(T(F)\), modulo the pairs
  \((i(a),i(a)^{-1})\) with \(a\in K_2(F)\).
  `TorusK2Cover.baerSumCoverExtension` is this group as an extension of
  \(T(F)\) by \(K_2(F)\).
- The map \(((a_1,t),(a_2,t))\mapsto(a_1a_2,t)\) from the pairs to
  \(E_{D_1+D_2}\) is a homomorphism by `TorusK2Cover.cocycle_add` and the
  commutativity of \(K_2(F)\). It kills the pairs \((i(a),i(a)^{-1})\). The
  induced map on the Baer sum is injective: a pair with image \(1\) is
  \(((a,1),(a^{-1},1))\). It is surjective: \((a,t)\) is the image of
  \(((a,t),(1,t))\).
- `TorusK2Cover.baerSumEquiv : E_{D₁+D₂} ≃* BaerSumCover hT D₁ D₂` is the
  inverse of that map. `TorusK2Cover.baerSumEquiv_apply`: it sends \((a,t)\)
  to the class of \(((a,t),(1,t))\).
  `TorusK2Cover.baerSumEquiv_eq_quotient_iff`: it sends \(e\) to the class of
  \(((a_1,t),(a_2,t))\) exactly when \(e=(a_1a_2,t)\).
- `TorusK2Cover.baerSumEquiv_inl` and `TorusK2Cover.rightHom_baerSumEquiv`:
  it is the identity on \(K_2(F)\) and lies over the identity of \(T(F)\).
  `TorusK2Cover.baerSumExtensionEquiv` is the resulting equivalence of
  extensions of \(T(F)\) by \(K_2(F)\).

## The Baer sum of two covers of \(G(k)\)

The setting is that of `SplitK2Cover`: a split pinning `p` of \(G\) over a
field \(k\), the simply connected cover \(C\) of the derived group with based
pinning `q`, Chevalley data `CD` and a Chevalley model `M`, and the full
Steinberg group \(\mathrm{St}\) of \(C\). Let \(\delta_1=(D_1,\eta_1)\) and
\(\delta_2=(D_2,\eta_2)\) be bisector data of \(Q_1\) and \(Q_2\), and let
`S₁ : SteinbergTorusCover q M δ₁ E₁` and
`S₂ : SteinbergTorusCover q M δ₂ E₂` be covers, with maps \(s_i\) from
\(\mathrm{St}\) and \(t_i\) from \(E_{D_i}\).

- `BisectorDatum.baerSumEquiv_torusCorootLift`: for a simple root \(\alpha\)
  and \(a\in k^\times\), `TorusK2Cover.baerSumEquiv` sends the lift
  \((\{\eta_1(\alpha^\vee)\eta_2(\alpha^\vee),a\},\alpha^\vee(a))\) for
  \(\delta_1+\delta_2\) to the class of the pair of lifts for \(\delta_1\)
  and \(\delta_2\), because
  \(\{\eta_1\eta_2,a\}=\{\eta_1,a\}\{\eta_2,a\}\).
- `SteinbergTorusCover.BaerSumGroup S₁ S₂` is the Baer sum of the two
  extensions of \(G(k)\) by \(K_2(k)\), whose kernels are central by the
  fields `central`.
- `SteinbergTorusCover.baerSumSteinbergHom` is
  \(g\mapsto[(s_1(g),s_2(g))]\); both coordinates lie over the image of
  \(g\) in \(G(k)\) (`baerSumSteinbergHom_apply`).
- `SteinbergTorusCover.baerSumTorusMap` is the map of Baer sums
  (`baerSumMap`, module `Langlands.GroupTheory.ExtensionFunctoriality`)
  induced by \(t_1\), \(t_2\), the identity of \(K_2(k)\) and
  \(T(k)\to G(k)\). `SteinbergTorusCover.baerSumTorusHom` is its composite
  with `TorusK2Cover.baerSumEquiv` (`baerSumTorusHom_eq`). It sends \((a,t)\) to
  \([(t_1(a,t),t_2(1,t))]\) (`baerSumTorusHom_apply`), and more generally an
  element whose image under `TorusK2Cover.baerSumEquiv` is the class of
  \((e_1,e_2)\) to \([(t_1(e_1),t_2(e_2))]\) (`baerSumTorusHom_of_eq`).
- `SteinbergTorusCover.baerSum S₁ S₂ :
  SteinbergTorusCover q M (δ₁.add δ₂) (BaerSumGroup S₁ S₂)` is the Baer sum
  as a cover for \(\delta_1+\delta_2\). Its fields are proved as follows.
  - `extension` and `central` are `baerSumExtension` and
    `baerSumExtension_central`.
  - `rightHom_steinbergHom` is that of `S₁`. `rightHom_torusHom` follows from
    `baerSumMap_rightHom` and `TorusK2Cover.rightHom_baerSumEquiv`, and
    `torusHom_inl` from `TorusK2Cover.baerSumEquiv_inl` and `baerSumMap_inl`.
  - `steinbergHom_torusWord`: by `BisectorDatum.baerSumEquiv_torusCorootLift`,
    the image of the lift for \(\delta_1+\delta_2\) is the class of the pair
    of images of the lifts for \(\delta_1\) and \(\delta_2\). This pair equals
    \((s_1(h_\alpha(a)),s_2(h_\alpha(a)))\) coordinatewise, by the fields of
    `S₁` and `S₂`.
  - `conj_steinbergHom`: by `baerSumTorusHom_apply` the conjugation is
    computed in the pairs. There it is coordinatewise, and \((a,t)\) and
    \((1,t)\) both lie over \(t\).
  - `generated`: write an element as the class of \((x_1,x_2)\). By
    `S₁.generated`, \(x_1=s_1(g)\,t_1(e_1)\). Let \(t\) be the point of
    \(e_1\), and let \(\sigma(t)=(1,t)\) be the section of \(E_{D_2}\)
    (`TorusK2Cover.sectionMap`). Then
    \(t_2(\sigma(t))^{-1}s_2(g)^{-1}x_2\) lies over \(1\in G(k)\), so it is
    the image of some \(c\in K_2(k)\). With \(e_2=\sigma(t)\,i(c)\), the pair
    \((e_1,e_2)\) lies over \(t\), its class is
    `TorusK2Cover.baerSumEquiv e` for some \(e\in E_{D_1+D_2}\), and the
    element is the image of \(g\) times the image of \(e\).
- `SteinbergTorusCover.baerSum_steinbergHom` and
  `SteinbergTorusCover.baerSum_torusHom` unfold the two maps of the cover.
