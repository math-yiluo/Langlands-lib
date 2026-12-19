# Weights of a Levi subgroup and of its preimage in the simply connected cover

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 147: for \(l\in L_{sc}(F)\),
\(v^{Q_L}_R(l)=v^L_R(l)=v^{L_{sc}}_{R_{sc}}(l)\). Here \(L_{sc}\) is the
preimage of a Levi subgroup \(L\) in the simply connected cover \(G_{SC}\) of
the derived group (§1.3, p. 107). It is a Levi subgroup of \(G_{SC}\), and its
space \(\mathfrak a_{R_{sc}}\cong\mathfrak a_R^G\) contains the directions of
\(\mathfrak a_L^G\), which are central in \(L\).

The module `Langlands.Endoscopy.Weighted.LeviCoverWeightProof` proves the
second equality in the form of `LeviCoverWeightStatement` from
`Langlands.Endoscopy.Weighted.CentralizerCover`:

- `leviCoverWeight : LeviCoverWeightStatement.{u, v, v', w'}`, for all
  universes.

So for heights `HL` of a group with root set `R` and Levi space `a`
(`IsRootSet R`, `IsLeviSpace R a`), matched heights
`CS : LeviCoverHeightData HL Bs Us MS Rs as` and a rational point `l` of the
cover with `IsPositiveOrthogonalSet R a (-HL.height (π l))`,

`twistedWeight R a (HL.height (π l)) = twistedWeight Rs as (CS.sc.height l)`,

where `π l` is `rationalPoints.map CS.π l`. No hypothesis is added: the
statement of `WeightHullStatement` enters through its proof `weightHull`
(module `Langlands.Endoscopy.Weighted.WeightHullProof`).

## The route

The module `Langlands.Endoscopy.Weighted.SimplyConnectedTransport` proves the
same equality, `IsCoverComparison.twistedWeight_eq'`, for a cover comparison,
where the range of the isometry is exactly \((\text{centralSpace }R)^\perp\).
For `IsLeviCoverComparison e Rs as R a` the range of `e` only contains
\((\text{centralSpace }R)^\perp\). The proof here follows the same plan and
replaces each use of the equality of ranges by the lemma `exists_pullback`.
It also proves the comparison of heights for `LeviCoverHeightData` with the
argument of `CoverHeightData.height_map`.

Throughout, `hc : IsLeviCoverComparison e Rs as R a`, with `E'` and `E`
finite-dimensional.

### Projection to the range of `e`

- `mem_roots_iff`, `map_mem_roots`, `mem_levi_iff`,
  `exists_eq_of_mem_orthogonal`: \(\alpha\in R\) exactly when
  \(\alpha=e\beta\) for some \(\beta\in R_s\); \(x\in\) `as` exactly when
  \(e x\in\) `a`; every vector of \((\text{centralSpace }R)^\perp\) is
  \(e x\) for some \(x\).
- `map_mem_centralSpace_iff`: \(e x\) is central for `R` exactly when \(x\) is
  central for `Rs`, since \(\langle e\beta, e x\rangle=\langle\beta,x\rangle\)
  and `e` carries `Rs` onto `R`.
- `exists_pullback`: for every \(y\in E\) there is \(x\in E'\) with
  \(\langle e z, y\rangle=\langle z, x\rangle\) for all \(z\in E'\) and
  \(y-e x\in\text{centralSpace }R\). Let \(K\) be the range of `e`; take
  \(e x\) to be the orthogonal projection of \(y\) to \(K\). Then
  \(\langle e z, y\rangle=\langle e z, e x\rangle=\langle z, x\rangle\), and
  \(y-e x\in K^\perp\). The field `range` gives
  \((\text{centralSpace }R)^\perp\le K\), so
  \(K^\perp\le(\text{centralSpace }R)^{\perp\perp}=\text{centralSpace }R\).
- `mem_levi_of_sub_mem`: if `a` is a Levi space, \(y\in\) `a` and
  \(y-e x\) is central, then \(x\in\) `as`. The central space lies in `a`
  (`GMFamily.centralSpace_le_of_isLeviSpace`), so \(e x\in\) `a`.

### Roots, Levi spaces and chambers

Let `a` be a Levi space for `R` (`ha`).

- `restrictedRoot_eq_zero_iff`: for \(\beta\in E'\), the restriction of
  \(\beta\) to `as` vanishes exactly when the restriction of \(e\beta\) to `a`
  vanishes. For \(y\in\) `a`, `exists_pullback` gives \(x\in\) `as` with
  \(\langle e\beta,y\rangle=\langle\beta,x\rangle\).
- `isRegular_map`: `e` maps regular points of `as` to regular points of `a`.
- `exists_isRegular_posSet_eq`: for a regular point \(h\) of `a`, the point
  \(x\) of `exists_pullback` is a regular point of `as`, and
  `posSet R (e x) = posSet R h`, since every root of `R` is some \(e\beta\)
  and \(\langle e\beta, e x\rangle=\langle\beta,x\rangle=\langle e\beta,h\rangle\).
- `isRootSet`: if `R` is a root set, so is `Rs`: `e` is injective and
  preserves inner products, so it carries reflections and Cartan integers of
  `Rs` to those of `R`.
- `isLeviSpace`: if `a = leviSpaceOf R h₀`, then `as = leviSpaceOf Rs x₀` for
  the point \(x_0\) of `exists_pullback` at \(h_0\), since
  \(\langle e\beta,h_0\rangle=\langle\beta,x_0\rangle\).
- `leviMap`, `leviMap_apply`, `leviMap_injective`: the injective linear map
  `as →ₗ[ℝ] a` given by `e`.
- `restrictedRoot_map`: `restrictedRoot a (e β) = hc.leviMap (restrictedRoot as β)`.
  The vector \(e\,\mathrm{pr}_{a_s}\beta\) lies in `a`, and for \(w\in\) `a`,
  with \(z\in\) `as` from `exists_pullback`,
  \(\langle e\beta-e\,\mathrm{pr}_{a_s}\beta, w\rangle
   =\langle\beta-\mathrm{pr}_{a_s}\beta, z\rangle=0\).
- `map_mem_posSet_iff`, `map_mem_restrictedRoots_iff`,
  `exists_eq_of_mem_restrictedRoots`, `map_mem_simpleRoots_iff`,
  `isAdjacentAlong_map`: `leviMap` identifies the positive, restricted and
  simple roots of the chamber `posSet Rs x` with those of `posSet R (e x)`,
  and `e` carries adjacent chambers of `as` along \(v\) to adjacent chambers
  of `a` along `hc.leviMap v`. The proofs are those of the corresponding
  results for `IsCoverComparison` in `SimplyConnectedTransport`.
- `isPositiveOrthogonalSet`: let `Hs : Finset E' → as` and `H : Finset E → a`
  satisfy
  \[
    e\bigl(H_s(\operatorname{posSet} R_s\,x)\bigr)
      =H(\operatorname{posSet} R\,(e x))
    \quad\text{for every regular point } x \text{ of } a_s
  \]
  (hypothesis `hheight`). If \(-H\) is a positive orthogonal set for `R` and
  `a`, so is \(-H_s\) for `Rs` and `as`: for chambers adjacent along \(v\),
  the difference of the values of \(-H\) at the image chambers is
  \(r\,e v\) with \(r\ge0\), and injectivity of `e` gives the difference for
  \(-H_s\).

### Relative spaces and weights

- `mem_relativeSpace_iff`: \(x\in\) `relativeSpace Rs as` exactly when
  \(e x\in\) `relativeSpace R a`. For the orthogonality to the central spaces:
  if \(e x\perp\text{centralSpace }R\) and \(c\in\text{centralSpace }R_s\),
  then \(e c\) is central and \(\langle c,x\rangle=\langle e c,e x\rangle=0\).
  Conversely, if \(x\perp\text{centralSpace }R_s\) and
  \(c\in\text{centralSpace }R\), `exists_pullback` gives \(z\) with
  \(\langle e x,c\rangle=\langle x,z\rangle\) and \(c-e z\) central; so
  \(e z\) is central, \(z\in\text{centralSpace }R_s\) and
  \(\langle x,z\rangle=0\).
- `relativeIsometry`, `relativeIsometry_apply`: `e` restricts to a linear
  isometry equivalence `relativeSpace Rs as ≃ₗᵢ[ℝ] relativeSpace R a`; it is
  onto because `relativeSpace R a` lies in
  \((\text{centralSpace }R)^\perp\), hence in the range of `e`.
- `starProjection_relativeSpace_map`: for every \(y\in E'\), the projection of
  \(e y\) to `relativeSpace R a` is \(e\) of the projection of \(y\) to
  `relativeSpace Rs as`. Every \(w\) of `relativeSpace R a` is \(e z\) with
  \(z\) in `relativeSpace Rs as`, and
  \(\langle e y-e\,\mathrm{pr}\,y, e z\rangle=\langle y-\mathrm{pr}\,y,z\rangle=0\).
- `projectedWeight_eq`: under `hheight`,
  `projectedWeight (relativeSpace R a) (-H)` over `parabolics R a` equals
  `projectedWeight (relativeSpace Rs as) (-Hs)` over `parabolics Rs as`.
  By `starProjection_relativeSpace_map` and `hheight`, `relativeIsometry`
  carries the projected point of `-Hs` at the chamber of \(x\) to the
  projected point of `-H` at the chamber of \(e x\); every chamber of `a` is
  of this form (`exists_isRegular_posSet_eq`). Then
  `projectedWeight_eq_of_linearIsometryEquiv` (module
  `Langlands.Endoscopy.Weighted.SimplyConnectedWeight`) applies.
- `twistedWeight_eq`: if `R` is a root set with Levi space `a`, \(-H\) is a
  positive orthogonal set and `hheight` holds, then
  `twistedWeight R a H = twistedWeight Rs as Hs`. Both weights are projected
  weights of the relative spaces by `weightHull`, applied on the side of `Rs`
  with `isRootSet`, `isLeviSpace` and `isPositiveOrthogonalSet`; then
  `projectedWeight_eq`.

### Heights

Throughout, `C : LeviCoverHeightData HL Bs Us MS Rs as`.

- `LeviCoverHeightData.leviHeight_map`: for `m` in `MS(F)`,
  `C.iso (C.sc.leviHeight m) = HL.leviHeight (πM m)`, from the field
  `project` and `localHeight_characterRestrict`.
- `LeviCoverHeightData.height_map`: if `a` is a Levi space and \(x\) is a
  regular point of `as`, then for `l` in `S(F)`,
  `C.iso (C.sc.height l (posSet Rs x)) = HL.height (π l) (posSet R (C.iso x))`.
  Write \(l=u\,m\,k\) in the Iwasawa decomposition of `C.sc` for the chamber
  of \(x\). By `embed`, `unipotent` and `level`, \(\pi(l)\) has the
  decomposition \(\pi(u)\,\pi_M(m)\,\pi(k)\) for the chamber of `C.iso x`,
  which is a chamber of `a` by `isRegular_map`. Heights do not depend on the
  decomposition (`TwistedHeightData.height_eq`), and `leviHeight_map`
  concludes.

### The statement

`leviCoverWeight` applies `IsLeviCoverComparison.twistedWeight_eq` to
`CS.comparison`, `H = HL.height (π l)` and `Hs = CS.sc.height l`, with
`hheight` given by `LeviCoverHeightData.height_map`.
