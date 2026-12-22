# The whole group as the top face of the parahoric averaging

This module derives Waldspurger, *Endoscopie et changement de caractéristique,
intégrales orbitales pondérées*, Lemma 5.5, in the form
`Facet.InheritedAveragingStatement` of `FacetInherited`, from the varying-test
lemma of §5.3, `Facet.FaceAverageStatement` of `FacetFaceAverage`. Lemma 5.3 is
applied with the whole group as the face. The theorem
`Facet.inheritedAveraging_of_faceAverage` has two hypotheses besides
`FaceAverageStatement`: the statement `Facet.ChartHeightStatement`, introduced
here, in each of the two fields. This file does not prove
`ChartHeightStatement` or `FaceAverageStatement`.

Throughout, `Y : Inherited t S W v₀ e P` has ambient chart `Y.C` with group
\(G\) and Levi \(M\) with roots \(S\subseteq R\). `U : Y.At Z` is the position
compact \(K\), with reduction `U.compact.red` onto the finite group \(H\) of
`Z : Residual t v`, and \(\rho(x)\) is its permutation `U.action d x` of the
grade at \((v,d)\).

## The height statement

`ChartHeightStatement` says: assume the standing hypotheses of Lemma 5.5 on
the residue field, the rank and the transport. These are `WaldspurgerGood N
(ringChar k)`, `Module.finrank ℤ D.X ≤ N`, `t.Invariant e` and
`t.Position v₀`. Then for every `Y : Inherited t S W v₀ e P`, the map
`Y.C.eval t e` is bijective. This map sends a \(t\)-fixed central direction
\(a\in\) `t.flat e R` to the homomorphism \(\chi\mapsto\langle a,\chi\rangle\)
on the rational characters of `Y.C.G`. The statement assumes only what Lemma 5.5
supplies about the chart. The theorem below applies it only to the ambient
charts of the two inherited data. For the Levi chart `Y.M` this is the field
`Inherited.height`. `Parabolic.height` asks for the same bijectivity for the
Levi of the face. When the face is the whole group that Levi is `Y.C`, and the
data of `Inherited` do not supply it. The statement is the identification
\(\operatorname{Hom}(X^*(G)_F,\mathbb R)\cong\mathfrak a_G\) of the real
rational characters of a connected reductive group with its fixed central
directions. Here the directions are written in the coordinates of the chart, as
`LeviHeightStatement` writes them for a Levi with Galois pinning data.

## The whole group as a face

- `rationalPoints_map_id` and `targetMapLinear_id_apply`: the identity morphism
  acts as the identity on rational points and on the Lie algebra.
- `Chart.Coordinates.Restricts.refl`: coordinates restrict to themselves along
  the identity.
- `Correction.neg`: the same correction with the opposite coefficient.
- `Inherited.topLocal`: \(G\) as a rational parabolic of itself with Levi
  itself (`isParabolicSubgroup_id`, `isRationalLeviSubgroup_id`). Its Iwasawa
  covering is trivial.
- `Inherited.top h : Y.Parabolic R R`: the face with Levi `Y.C`, Levi
  inclusion `Y.i`, the identity into \(G\), the trivial unipotent radical
  `kernelUnit` and the base model. Its height field is `h`.
- `Inherited.topSlice h U d`: the slice of this face with the coordinates
  `Y.f`, the range of `U.compact` at depth \(d\), the base of `Y` and
  `Y.parabolics`.
- `top_chambers`: every parabolic with Levi \(M\) lies in \(G\), so the
  chambers of the face are all the indices of `Y.parabolics`.

## The test

The proof applies Lemma 5.3 to the varying test
\(\psi(H,\sigma)(a)=\varphi(\sigma^{-1}a)\), which ignores the height \(H\).

- `top_shifted`: for \(x\in K\), the shifted face integral at \(x\) with test
  \(a\mapsto\varphi(\rho(x)^{-1}a)\) is `U.value z hz m φ`. The compatible
  quotient measure is invariant under the right translation \(q\mapsto qx\)
  (`IsCompatible.right_invariant`, `MeasurePreserving.integral_comp`). On the
  coset of \(g\), the vertices of the face at \(x\) are those of
  `Y.parabolics.vertices` at the coset of \(gx\), reindexed by the chambers,
  and the two families have the same range. For the tests,
  \((gx)^{-1}X=x^{-1}(g^{-1}X)\), and `At.Inclusion.inflate_action` and
  `At.Inclusion.pull_action` for `At.Inclusion.refl U` turn the action of
  \(x^{-1}\) on the inflated test into \(\rho(x^{-1})=\rho(x)^{-1}\) on the
  grade.
- `top_integral`: so the integrand of `Parabolic.Slice.integral` is constant
  on \(K\), and the normalized integral is `U.value z hz m φ`. The volume of
  \(K\) is positive (`volume_pos`).
- `fibre_mass`: the fibre of the reduction over \(\operatorname{red}(y)\) is
  the left translate by \(y\) of the kernel. By left invariance of Haar measure
  every fibre has the mass of the kernel.
- `top_meanTest`: the mean test of \(\psi\) is `Z.average φ`. With the locally
  constant label `U.compact.red`, `integral_labels` writes the mean as
  \(\sum_h p_h\,\varphi(h^{-1}a)\), where \(p_h\) is the share of the fibre
  over \(h\) in \(K\). The shares are equal by `fibre_mass` and their sum is
  one, so \(p_h=|H|^{-1}\). Reindexing by \(h\mapsto h^{-1}\) gives the
  average.

## Lemma 5.5

- `Inherited.Lower.neg`: the lower data of a correction serve unchanged for
  the correction with the opposite coefficient. Their values are equal.
- `Inherited.expands_of_descends`: if the top slice descends for \(\psi\) with
  corrections \(a_j\) (`Parabolic.Slice.Descends`), then `U.Expands φ` holds
  for the corrections `(a j).neg`. On each regular orbit the descent gives
  \(J(\varphi)-J(\overline\varphi)=\sum_j c_j J_j\) by `top_integral` and
  `top_meanTest`. Here the value of the top slice is `U.value` by definition.
  Changing sign gives the expansion.
- `inheritedAveraging_of_faceAverage`: for the two fields, the height
  bijectivity of `Y.C` and `Y'.C` comes from `ChartHeightStatement`, applied
  to the hypotheses of Lemma 5.5 on \(N\), the rank, `t.Invariant e` and
  `t.Position v₀`.
  `FaceAverageStatement` is applied to the two top slices with the identity
  inclusions and the test \(\psi\). All transports there are \(t\). Its
  corrections, with opposite coefficients, expand \(\varphi\) in both fields,
  and their admissibility is the admissibility it gives.
