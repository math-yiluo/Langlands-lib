# Proof of the rank-two finite-level character extension

The theorem `Langlands.KazhdanPatterson.kpRankTwoWhittakerExtension` proves
`KPRankTwoWhittakerExtensionStatement` at its universe parameter `u`:

```lean
theorem kpRankTwoWhittakerExtension : KPRankTwoWhittakerExtensionStatement.{u}
```

The helper results are in the namespace
`Langlands.KazhdanPatterson.KPRankTwoWhittakerExtension`. Throughout, \(D\) is the adelic
cocycle datum `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs`, \(\sigma\) is
its rational lift, \(H\) is the inducing torus `kpRankTwoWhittakerAdelicTorus D S`, the image
under `coverMap` of the restricted families with components in the local tori
`kpRankTwoWhittakerLocalTorus D S v`, and \(P\) is `kpPowerCenterPreimage D 0`. For \(c=0\) and
rank two, \(P\) is the preimage of the diagonal matrices whose entries are \(n\)-th powers of
idèles (`mem_torusScalarPowerSubgroup_two_zero_iff`, `mem_kpPowerCenterPreimage_iff`).

## Commutativity of the inducing torus

`localTorus_commute` shows that two elements of a local torus commute. For lifts of
\(\mathrm{diag}(t)\) and \(\mathrm{diag}(s)\), `CentralTwoCocycle.commutator_of_commute` writes the
commutator as the ratio of the two cocycle values. `levelNormalized_diagonal_ratio` identifies this
ratio with `torusCommutatorPairing`. Its proof is that of the private lemma
`kpLocalLevel_diagonal_ratio` of `KPAdelicTorusCommutator`. It compares the level-normalized
cocycle with the Bruhat-section cocycle `steinbergKPCocycle` and evaluates the latter by
`steinbergKPCocycle_diagonal`, with the hypothesis `hcoeff` on the torus defects. For rank two and
\(c=0\) the pairing is \((t_1,s_2)_v/(s_1,t_2)_v\) (`torusCommutatorPairing_two_zero`), written
here with coordinates indexed from one. `pairing_eq_one_of_mem_coordinates` shows
\((t_1,s_2)_v=1\) for \(t,s\) in the torus coordinates
`kpRankTwoWhittakerTorusCoordinates n S v`:

- at a place of \(S\), \(t_1\) is an \(n\)-th power (`exists_pow_eq_of_mem_localPowers`), and
  the symbol, with values in the \(n\)-th roots of unity, is trivial on \(n\)-th powers in either
  argument (`pairing_pow_left`, `pairing_pow_right`);
- at a finite place outside \(S\), both entries have order divisible by \(n\), so each is an
  \(n\)-th power times a unit (`ker_exponentMod_le`, `exists_pow_mul_of_mem_exponentMod_ker`).
  The place is tame by `KPRankTwoWhittakerLevels.tameAway`, and the symbol of two units is
  trivial there (`finitePlaceSteinbergSymbol_units`). Units of valuation one in the adic
  completion have norm one in the completion used by the symbol
  (`unitsComparison_mem_finitePlaceUnits`);
- at an infinite place every unit is an \(n\)-th power, since the field is totally complex
  (`mem_powMonoidHom_range_of_isTotallyComplex`).

Hence restricted families with components in the local tori commute componentwise, and their
images under the homomorphism `coverMap` commute: \(H\) is commutative.

## The subgroups of the inducing torus

- `kpPowerCenterPreimage_le_adelicTorus`: \(P\le H\). The components of an element of \(P\) lie
  over diagonal matrices of local \(n\)-th powers (`right_apply_of_projection_eq_kpIdelicDiagonal`,
  `mem_localPowerTorus_of_mem`), and these local power tori `localPowerTorus D v` lie in the local
  tori (`localPowerTorus_le_localTorus`). Conversely an element of a local power torus at one
  place embeds into \(P\) (`localEmbedding_mem_kpPowerCenterPreimage`), using the idèle
  `singlePlaceIdele` with the given component.
- `adelicLevelTorus D L` is the image \(L\) of the restricted families whose component at a finite
  place lies in `KPRankTwoWhittakerLevels.localLevel D L v ⊓ kpRankTwoWhittakerLocalTorus D S v`
  and whose component at an infinite place is trivial (`levelTorus`). It lies in \(H\).
- The lifted rational intersection is \(R=\sigma(\text{rational diagonal})\cap H\).

## Triviality of the quasicharacter on \(P\cap RL\)

`eq_one_of_mem_adelicLevelTorus` shows \(\omega=1\) on \(P\cap L\). Write an element as the image of
a family \(y\). Each component lies in a local power torus, so each one-place piece
`D.localEmbedding v (y v)` lies in \(P\). It also lies in the lifted level, so \(\omega\) is
trivial on it by `IsTrivialOnKPRankTwoWhittakerLevels`. The truncation `truncate D y F` agrees with
\(y\) on a finite set \(F\) and is one elsewhere; its image is a finite product of such pieces
(`truncate_insert`). On the box of families with components in `levelTorus D L v`,
`RestrictedProduct.coordinateBoxHomeomorph` gives the product topology, in which the truncations
converge to \(y\). Since `coverMap` and \(\omega\) are continuous, \(\omega\) of the element is the
limit of the constant value \(1\).

`rational_mem_kpPowerCenterPreimage` shows \(R\cap PL\subseteq P\). Let
\(\sigma(\mathrm{diag}(t))=p\ell\) with \(p\in P\), \(\ell\in L\). This element lies in \(H\), so
`kpRankTwoWhittakerRationalIntersection` writes \(t_i=b_i^n e_i\) with \(S\)-units \(e_i\). At a
place \(v\in S\), the component of \(\ell\) lies in the image of the splitting
`KPRankTwoWhittakerLevels.splitAt`. Its matrix lies in the principal congruence subgroup and is
diagonal, so its entries are \(n\)-th powers by `IsKPRankTwoWhittakerPowerLevel`. The entries of
the component of \(p\) are \(n\)-th powers too, so both rational entries \(t_i\) are local
\(n\)-th powers at \(v\), and so are both \(e_i\). The comparison of the two local coordinates of a
rational element (`compare_finitePrincipalCoordinate`) states this in the form of
`KPSUnitPowerDetectionStatement`. Then `kpSUnitPowerDetection` makes each \(e_i\) the \(n\)-th
power of an \(S\)-unit, so \(t\) is a tuple of global \(n\)-th powers. Its lift lies in \(P\),
because a rational diagonal matrix is the idelic diagonal matrix of its principal idèles
(`rational_diagonal_eq_kpIdelicDiagonal`).

Now if \(p\in P\) equals \(r\ell\) with \(r=\sigma(\mathrm{diag}(t))\in R\) and \(\ell\in L\), then
\(r\in P\) by the preceding paragraph, so \(\ell=r^{-1}p\in P\cap L\). The quasicharacter is trivial
on \(r\) by the rational condition in `IsKPEisensteinCharacter` and on \(\ell\) by the first
paragraph, so \(\omega(p)=1\).

## The extension

`exists_character_extension`: in a commutative group, a homomorphism to \(\mathbb C^\times\) on a
subgroup \(P\) that is trivial on \(P\cap N\) extends to the whole group, trivially on \(N\). It
factors through the injection of \(P/(P\cap N)\) into the quotient by \(N\) and extends from there
by `Langlands.Topology.exists_complex_character_extension`, Baer's criterion for the divisible
group \(\mathbb C^\times\). It is applied to \(H\), the subgroup \(P\), the restriction of \(\omega\)
and \(N=R\cdot L\). The extension \(\omega_*\) equals \(\omega\) on \(P\), and it is trivial on \(R\)
and on \(L\). For \(v\) a finite place and \(x\) in the lifted level with `D.localEmbedding v x` in
\(H\), the component \(x\) lies in the local torus (`mem_localTorus_of_coverMap_mem`), so
`D.localEmbedding v x` lies in \(L\) and \(\omega_*\) is trivial on it.

## Continuity

`continuous_of_eq_on_powerCenter_level` proves that every homomorphism on \(H\) that agrees with
the continuous \(\omega\) on \(P\) and is trivial on \(L\) is continuous.

- For each place \(v\), the local restriction \(\chi_v\) of \(\omega_*\) to the local torus is
  continuous. The local power torus is open in the local torus
  (`isOpen_localPowerTorus_subgroupOf`). The \(n\)-th powers are open in the units of every
  completion: at a finite place by `GaloisCohomology.Local.isOpen_range_powMonoidHom`, at an
  infinite place because all units are \(n\)-th powers
  (`isOpen_range_powMonoidHom_placeCompletion`). `diagonalMatrixUnits` is inducing
  (`isInducing_diagonalMatrixUnits`), and the projection of the local cover is continuous. On the
  open local power torus \(\chi_v\) is \(\omega\) composed with the continuous
  `RestrictedProductCocycleData.continuous_localEmbedding`, so
  `Langlands.Topology.continuous_monoidHom_of_open_subgroup` applies.
- Let \(T\) be the finite set of places that are infinite, lie in \(S\), or have a lifted level
  that is not open. The box of families whose components outside \(T\) lie in the lifted levels
  is open (`RestrictedProduct.isOpen_coordinateBox`). For a family \(y\) in this box with image in
  \(H\), the components lie in the local tori (`mem_localTorus_of_coverMap_mem`), and the quotient
  of \(y\) by its truncation to \(T\) has image in \(L\). Hence
  \(\omega_*(\mathrm{coverMap}\,y)=\prod_{v\in T}\chi_v(y_v)\), which is a continuous function of
  \(y\).
- `coverMap` is an open map (`coverMap_isOpenQuotientMap`). The image of a small open
  neighbourhood of the identity in the box is therefore a neighbourhood of the identity in \(H\),
  on which \(\omega_*\) takes values near \(1\). Continuity at the identity gives continuity
  (`continuous_of_continuousAt_one`).

## Sources

D. A. Kazhdan, S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.3,
pp. 128–129 (PDF pp. 95–96). Literature ID `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
[Kazhdan–Patterson, *Metaplectic forms*, §II.3, pp. 128–129](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

On p. 128 the source defines the local groups \(H_{*,v}\) and the family \(\Omega_\varepsilon(\mathfrak A)\),
and on p. 129 it states that \(\omega\) extends to \(\tilde H_{*,\mathbb A}\) with the three
triviality conditions. Its argument uses assumption (A) to describe the rational intersection
through the group \(U_n(\mathfrak A)\) of \(S(\mathfrak A)\)-units that are local \(n\)-th powers
at every place of \(S(\mathfrak A)\): the projection of the rational intersection is
\(H_{n,k}\) times the matrices \(\mathrm{diag}(a,b)\) with \(a\in U_n(\mathfrak A)\) and
\(b\in U(\mathfrak A)\). It then seeks local quasicharacters \(\omega_{*,v}\) such that the
product \(\prod_{v\in S_\infty(\mathfrak A)}\omega_{*,v}(s_v(\mathrm{diag}(a,b)))\), over
\(S_\infty(\mathfrak A)=S(\mathfrak A)\cup\{v : v\ \text{archimedean}\}\), is trivial for
\(a\in U_n(\mathfrak A)\), \(b\in U(\mathfrak A)\). It notes that this quasicharacter already has
trivial restriction to the matrices \(\mathrm{diag}(a,b)\) with
\(a,b\in U^n(\mathfrak A)=\{u\in U(\mathfrak A) : u\in k^{\times n}\}\), the \(S(\mathfrak A)\)-units
that are global \(n\)-th powers, and concludes that such \(\omega_{*,v}\) exist.

The proof here uses the same arithmetic in a different arrangement.
`kpRankTwoWhittakerRationalIntersection` writes both diagonal entries of a lifted rational
element of the product of \(P\) and the level image as an \(n\)-th power times an \(S\)-unit, and
the level splitting with the power-level hypothesis makes both \(S\)-units local \(n\)-th powers
at the places of \(S\). The inference from these local powers to global \(n\)-th powers, in
both entries, is the formal proof's application of `kpSUnitPowerDetection` to each entry; it
places the element in \(P\). The proof then replaces the construction of the local factors by the
algebraic extension from \(P\cdot R\cdot L\) and the continuity argument above. The commutativity of \(\tilde H_{*,\mathbb A}\), which the source
records on p. 128 as maximal isotropy of the local groups, is proved here from the commutator
formula of the Weil-symbol cover.
