# The simply connected cover in the descent of weights

Sources:

- J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
  Ann. 343 (2009):
  - §1.3, p. 107: \(G_{SC}\) is the simply connected cover of the derived
    group of \(G\), and for a subgroup \(H\) of \(G\), \(H_{sc}\) is the
    preimage of \(H\) in \(G_{SC}\), which "n'a aucune raison d'être
    simplement connexe";
  - §4.4, p. 144: for \(L\in\mathcal L^G(R)\), \(L_{sc}\) is the preimage of
    \(L\) in \(G_{SC}\) and \(K_{L_{sc}}\) the preimage in \(L_{sc}(F)\) of
    \(K_L=K\cap L(F)\);
  - §4.4, pp. 146–147: the Iwasawa decomposition \(x=luk\) with
    \(l\in L_{sc}(F)\), \(u\in U_{Q_L}(F)\), \(k\in K_{SC}\), and for
    \(l\in L_{sc}(F)\) the equalities
    \(v^{Q_L}_R(l)=v^L_R(l)=v^{L_{sc}}_{R_{sc}}(l)\), which turn the formula
    of the lemma of §4.3 (p. 143) into the one of §4.4.

In §4.4 the ambient group \(G\) of the source is the connected centralizer
\(D\) of the descent. The setting is that of
`Langlands.Endoscopy.Weighted.CentralizerPositivity`: a twisted hyperspecial
Levi model `T`, a point `P` of finite order prime to \(p\) with connected
centralizer \(D\) = `P.D`, a model `C` of \(D\) in good position whose integral
points are \(K_\eta\), a Levi subgroup `L : CentralizerLevi C` of \(D\) (its
group `L.R` is written \(R\) in the source), and an arrangement
`A : CentralizerArrangement L` with Levi spaces
\(\mathfrak b=\mathfrak a_{\tilde M}\) = `A.Rr'.subtorusSpace A.V'.f` and
\(\mathfrak a=\mathfrak a_R\) = `A.Rr.subtorusSpace A.V.f`.

## Comparison of Euclidean spaces

`IsLeviCoverComparison e Rs as R a`, for a linear isometry
`e : E' →ₗᵢ[ℝ] E`, says:

- `range`: \((\text{centralSpace }R)^\perp\le\operatorname{range}e\), that is,
  the span of \(R\) lies in the range of \(e\);
- `roots`: \(e\) carries the finite set `Rs` onto `R`;
- `levi`: `as = a.comap e`.

`IsCoverComparison` (in `Langlands.Endoscopy.Weighted.SimplyConnectedWeight`)
asks for the equality \(\operatorname{range}e=(\text{centralSpace }R)^\perp\).
That equality describes the simply connected cover of the derived group of a
Levi subgroup \(L\), whose space is \(\mathfrak a_R^L\). The group \(L_{sc}\) of
§4.4 is different: it is the preimage of \(L\) in \(D_{SC}\), a Levi subgroup
of \(D_{SC}\), and its space is \(\mathfrak a_{R_{sc}}\cong\mathfrak a_R^D\),
which contains the directions of \(\mathfrak a_L^D\), central in \(L\). So
only the inclusion holds, and the theorem
`IsCoverComparison.isLeviCoverComparison` records that every cover comparison
is a Levi cover comparison.

`LeviCoverHeightData HL Bs Us MS Rs as` has the fields of `CoverHeightData`
(in `Langlands.Endoscopy.Weighted.SimplyConnectedHeight`) with
`IsLeviCoverComparison` in place of `IsCoverComparison`: heights `sc` on
\(L_{sc}\) with Levi component `MS`, the isometry `iso`, the morphisms
`π : S ⟶ G` and `πM : MS ⟶ M`, and the conditions that \(\pi\) carries the
hyperspecial subgroup, the Levi components and the unipotent radicals of the
chambers into those of `HL`, and that `iso` is the map induced by `πM` on the
spaces of characters (`project`).

## The weight of a Levi subgroup of the cover

`LeviCoverWeightStatement` says: for heights `HL` of a group with roots `R`
and Levi space `a`, with `IsRootSet R` and `IsLeviSpace R a`, matched heights
`CS : LeviCoverHeightData HL Bs Us MS Rs as`, and \(l\) a rational point of
the cover, if `IsPositiveOrthogonalSet R a (-HL.height (π l))` then

`twistedWeight R a (HL.height (π l)) = twistedWeight Rs as (CS.sc.height l)`.

This is the equality \(v^L_R(l)=v^{L_{sc}}_{R_{sc}}(l)\) of p. 147. Why it
holds: writing \(l=muk\) in the Iwasawa decomposition of the chamber of a
regular \(x\in\) `as`, the fields `level`, `embed` and `unipotent` give the
decomposition \(\pi(l)=\pi(m)\pi(u)\pi(k)\) for the chamber of `iso x`, and
`project` gives that `iso` carries the height of \(l\) at `posSet Rs x` to the
height of \(\pi(l)\) at `posSet R (iso x)`: the height of \(m\) pairs with the
restriction of a character of \(M\) as the height of \(\pi(m)\) pairs with the
character. For `CoverHeightData` this is `CoverHeightData.height_map`, whose
argument uses only the fields shared with `LeviCoverHeightData`, and the
module `SimplyConnectedHeight` proves the equality of weights as
`CoverHeightData.twistedWeight_map`. Here the range of `iso` may be larger
than the span of `R`: the chambers still correspond, because `iso` carries
`Rs` onto `R` and a chamber of `R` is cut out by the inner products with the
roots, and under the positivity both weights are volumes of convex hulls
(`WeightHullStatement`, proved in the Library as `weightHull`) of families
that `iso` matches isometrically. This file states the equality and does not
prove it.

## The groups

`CentralizerCover L` collects the simply connected cover of the derived
group of \(D\) and the preimage of \(R\):

- `d : derived ⟶ P.D` and `πD : cover ⟶ derived` with
  `IsSimplyConnectedDerivedCover d πD` (in
  `Langlands.GroupScheme.SimplyConnected.DerivedCover`), so `cover` is
  \(D_{SC}\);
- an integral model `model` of \(D_{SC}\), reductive, whose integral points
  are the preimage of \(K_\eta\) under \(D_{SC}(F)\to D(F)\) (`level`); this is
  \(K_{SC}\);
- `iR : leviSc ⟶ cover` representing the preimage of the image of
  `L.l ≫ L.p`, so `leviSc` is \(R_{sc}\), with `πR : leviSc ⟶ L.R` and the
  square `leviMap`.

`FaceCover Cv FLv`, for a face Levi subgroup `FLv : FaceLevi A.Rr A.V Q` (in
`Langlands.Endoscopy.Weighted.CentralizerFace`, the centralizer \(L_Q\) in
\(D\) of the cocharacter `FLv.ν` of the face `Q`), is the preimage
\(L_{sc}\) of \(L_Q\): `incl : group ⟶ Cv.cover` represents the preimage of
`Dynamic.centralizer` of that cocharacter, `π : group ⟶ FLv.group` is the map
\(L_{sc}\to L_Q\) with the square `map`, and `rS` is the inclusion
\(R_{sc}\subseteq L_{sc}\) (`inLevi`).

`LeviCoverHeightData.IsActual FC CS` asks that `CS` be built on these maps:
`CS.π = FC.π`, `CS.πM = Cv.πR`, the Levi component of `CS.sc` embedded by
`FC.rS` and the identity automorphism. `LeviCoverHeights FC HL Us` bundles a
Euclidean space `E'`, roots `Rs`, a Levi space `as`, matched heights `data`
and the proof that they are actual.

## The statements

- `CentralizerCoverStatement`: every Levi `L : CentralizerLevi C` has a
  `CentralizerCover L`.
- `FaceLeviStatement`: for an arrangement `A`, every face `Q` of the
  chambers of `A.R` in \(\mathfrak a\) has a `FaceLevi A.Rr A.V Q`
  (p. 146: the Levi subgroup \(L_Q\) of the face is the centralizer of a
  cocharacter of \(A_R\)).
- `FaceCoverStatement`: every face Levi subgroup has a `FaceCover`.
- `LeviCoverHeightStatement`: for actual heights `FL` on a face Levi
  subgroup \(L_Q\) with \(K_L=K_\eta\cap L_Q(F)\) and origin \(1\), and the
  unit `Us` of \(L_{sc}\) with \(K_{L_{sc}}\) the preimage of \(K_\eta\) and
  origin \(1\), there are `LeviCoverHeights FC FL.levi Us`.

The statements that involve faces quantify over an arrangement `A`: the
realization `A.Rr` of the roots and its inner product, invariant under the
reflections of the realized roots (`RootRealization.RealizesReflections`), are
the data in which faces and Levi spaces are read. This file states these four
existence results and does not prove them.

## Theorems proved here

- `LeviFaceHeightData.isPositiveOrthogonalSet_levi`: under
  `CentralizerPositivityStatement`, for actual heights `CH` of the descent
  and heights `FL` on a face Levi subgroup \(L_Q\), the negative heights of
  every \(l\in L_Q(F)\) form a positive orthogonal set for
  `leviRoots A.R Q`. Proof: positivity gives the property for the heights of
  \(l\) in \(D\); `isPositiveOrthogonalSet_face` restricts it to the chambers
  containing the face, and `isPositiveOrthogonalSet_congr` with
  `FL.height_face` at \(u=k=1\) identifies those heights with the heights of
  \(l\) in \(L_Q\).
- `CentralizerArrangement.twistedWeight_eq_sum_coverWeight`: the formula of
  §4.4 on the simply connected cover. From `CentralizerPositivityStatement`,
  `LeviFaceHeightStatement`, `LeviCoverHeightStatement` and
  `LeviCoverWeightStatement`, for an arrangement `A`, a transverse offset
  \(\xi\), actual heights `CH`, for each Levi space \(L'\) the face Levi
  subgroup of the face `descentSection … ξ L'`, its preimage in \(D_{SC}\) and
  the units \(K_L\), \(K_{L_{sc}}\), there are actual heights on the
  \(L_Q\) and on the \(L_{sc}\) such that for \(x\in D(F)\) written as
  \(x=\pi(l)\,u\,k\) with \(l\in L_{sc}(F)\), \(u\) in the unipotent radical
  and \(k\in K_\eta\) for every face,
  \[
  v_{\tilde M}(x)=\sum_{L'}d^{\tilde G}_R(\tilde M,L')\,
  v^{L_{sc}}_{R_{sc}}(l_{L'}),
  \]
  with the coefficients `dDescent`. Proof:
  `CentralizerArrangement.twistedWeight_eq_sum_leviWeight_of_positivity`
  (with `weightHull` and `WeightProjection.weightProjection`) gives the
  formula with the weights \(v^{L_Q}_R(\pi(l))\); for each face,
  `LeviCoverWeightStatement`, applied with `isRootSet_leviRoots`,
  `isLeviSpace_leviRoots_of_mem_faces` and
  `LeviFaceHeightData.isPositiveOrthogonalSet_levi`, replaces it by
  \(v^{L_{sc}}_{R_{sc}}(l)\).
