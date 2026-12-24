# Volumes of full fixers over two fields and the Levi masses

This module states, at the level of a single chart, that the mass of the
full fixer of a position depends only on the data over the residue field,
and derives from it the first clause of `HeightLawStatement` and the
comparison `LeviMassStatement` of the Levi masses. It states
`FixerVolumeStatement` and does not prove it; the two consequences are
proved from it and from the statements named below.

## Source

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5. In §4.1
(p. 1776), for a point \(v\) of \(V_d^{(p)}\), the mass of the stabilizer
\(G_{d,v}\) for the Haar measure of the reference [11], §3.2, is
\(|\bar G_{d,v}|\,q^{-\dim(\bar G_{d,v})/2}\), where \(\bar G_{d,v}\) is the
reductive quotient over the residue field \(\mathbb F_q\); so it does not
depend on \(F\). Here \(V_d^{(p)}=V_d\cap(X_*\otimes\mathbb Z_{(p)})\)
(§§1.3 and 3.2): the coordinates of \(v\) have denominators prime to
\(p\). For two such points the quotient
\(\operatorname{mes}(G_{d,v})/\operatorname{mes}(G_{d,v_0})\), which is the
mass of \(G_{d,v}\) for the Haar measure giving \(G_{d,v_0}\) mass one, does
not depend on \(F\) either. In
the proof of Proposition 6.9 (p. 1807), formula (14) has the constant
\[
c(n')=\operatorname{mes}(U^{S'}_{d'}\cap\operatorname{Ad}(n'_F)G'_{d',v'})^{-1}
\operatorname{mes}(R'_{d'}\cap\operatorname{Ad}(n'_F)G'_{d',v'})^{-1},
\]
and the comparison of the two fields uses that its Levi factor
\(\operatorname{mes}(R'_{d'}\cap\operatorname{Ad}(n'_F)G'_{d',v'})\) is the
same over both.

`FixerVolumeStatement` is a generalization of this comparison, motivated
by §4.1, and is not a statement of the source. The position `v` is any
rational point satisfying the root equations of `t.Position` (module
`FacetChart`), which bound no denominators: for split adjoint \(A_1\) with
trivial root permutation and zero shifts, the value \(1/p\) on the simple
root is allowed, and this point is not in \(V_d^{(p)}\). The statement
is formulated for a chart rather than for the groups of §4.1 so that it
applies to the Levi charts of `LeviMassStatement`.

## Contents

- `FixerVolumeStatement`: let \(k\) be a finite field and \(F\), \(F'\)
  local fields with residue field \(k\). Let `C : Chart R P` and
  `C' : Chart R P'` be charts over \(F\) and \(F'\) normalized by the same
  words `w` (`Chart.NormalizedBy`, module `FacetNormalization`) and
  realizing the same transport `t : Transport R k` (`Chart.Realizes`,
  module `FacetChart`). Assume `WaldspurgerGood N (ringChar k)`,
  `Module.finrank ℤ D.X ≤ N`, `t.Position v₀` and `t.Position v`; these
  are the root equations of the transport, with no condition on the
  denominators of `v₀` and `v`, unlike membership in \(V_d^{(p)}\). Let
  `M₀ : IntegralModel 𝒪[F] F C.G` and `M₀' : IntegralModel 𝒪[F'] F' C'.G`
  be integral models whose integral points are exactly the full fixers of
  `v₀`, that is `g ∈ M₀.integralPoints ↔ C.Fixes v₀ g` and likewise over
  \(F'\). Then
  \[
  \texttt{(RationalLie.groupHaar M₀).real \{g | C.Fixes v g\}}
  = \texttt{(RationalLie.groupHaar M₀').real \{g | C'.Fixes v g\}}.
  \]
  `RationalLie.groupHaar M` is the Haar measure giving the integral points
  of `M` mass one, and `Chart.Fixes v g` (module `FacetBase`) says that
  \(g\) lies in the full fixer \(G(F)_v\) of \(v\). So the statement is
  \(\operatorname{mes}(G(F)_v)/\operatorname{mes}(G(F)_{v_0})
  =\operatorname{mes}(G'(F')_v)/\operatorname{mes}(G'(F')_{v_0})\).

- `Inherited.At.volume_eq_of_fixerVolume`: from `FixerVolumeStatement`,
  for inherited data `Y`, `Y'` over \(F\), \(F'\) of the same transport,
  words and base point, and positions `U : Y.At Z`, `U' : Y'.At Z` at the
  same residual, `U.volume = U'.volume`. This is the first clause of
  `HeightLawStatement` (module `FacetHeightLaw`). The compact `U.compact.K`
  is the full fixer of `v` by `U.full`, and `Y.base.model` has the full
  fixer of `v₀` as integral points by `Y.base.points`.

- `Inherited.Parabolic.leviMass_one_eq_of_fixes`: for a rational parabolic
  `J : Y.Parabolic T q` with Levi map `J.l`, if a rational point \(x\) of
  the Levi satisfies `J.L.Fixes v x ↔ Y.C.Fixes v (rationalPoints.map J.l x)`
  for all \(x\), then `J.leviMass U 1` is the mass of `{x | J.L.Fixes v x}`
  for `RationalLie.groupHaar J.model`.

- `Inherited.Parabolic.mem_model_iff`: under the same compatibility at
  `v₀`, the integral points of `J.model` are the full fixer of `v₀` in the
  Levi. This combines `J.compact` with `Y.base.points`.

- `leviMass_of_fixerVolume`: `LeviMassStatement` (module `FacetLeviMass`)
  follows from `FixerVolumeStatement`, from `LeviFixesStatement` (module
  `FacetLeviFixes`) over \(F\) and over \(F'\), and from
  `SubsystemTransportStatement` (module `FacetSubsystem`) over \(F\) and
  over \(F'\).

## Proof of `leviMass_of_fixerVolume`

Let `J : Y.Parabolic T q` and `J' : Y'.Parabolic T q`. The Levi charts
`J.L`, `J'.L` restrict `Y.C`, `Y'.C` (field `J.restricts`), so
`SubsystemTransportStatement` gives transports `s`, `s'` with
`t.Restricts s _` and `t.Restricts s' _` realized by `J.L` and `J'.L`;
`Transport.Restricts.unique` identifies `s` with `s'`. The positions `v₀`,
`v` of `t` are positions of `s` by `Transport.Restricts.position`, and the
Levi charts are normalized by the restricted words by
`Chart.NormalizedBy.restrict`. `LeviFixesStatement` at `v` turns both Levi
masses into masses of full fixers of `v` in the Levi
(`leviMass_one_eq_of_fixes`), and at `v₀` it makes `J.model`, `J'.model`
integral models with the full fixers of `v₀` as integral points
(`mem_model_iff`). `FixerVolumeStatement` for the two Levi charts then
gives the equality.

## Why the statement is at the level of a chart

`HeightLawStatement` compares positions of two inherited data at a common
residual `Z : Residual t v`. The Levi masses of `LeviMassStatement` are
masses in the Levi subgroups, which carry no inherited datum or residual of
their own here, so the first clause of `HeightLawStatement` does not apply
to them. `FixerVolumeStatement` asks only for charts, a transport, positions
and an integral model whose integral points are the full fixer of `v₀`, so
it applies to the Levi charts with the models `J.model`, and it also gives
the first clause of `HeightLawStatement`.

## Proof route for `FixerVolumeStatement`

The full fixers \(G(F)_v\) and \(G(F)_{v_0}\) are compact open
(`fullFixerTopology`, module `FacetFixerOpenCompact`), so by invariance of
the Haar measure
\[
\frac{\operatorname{mes}(G(F)_v)}{\operatorname{mes}(G(F)_{v_0})}
=\frac{[G(F)_v : G(F)_v\cap G(F)_{v_0}]}
{[G(F)_{v_0} : G(F)_v\cap G(F)_{v_0}]}.
\]
`FixerVolumeStatement` is the assertion that this ratio of intersection
indices is the same over \(F\) and over \(F'\); this field independence is
the comparison to be proved.

When \(v\) and \(v_0\) lie in \(V_d^{(p)}\), it follows from the formula of
§4.1: the ratio is
\[
\frac{|\bar G_v(k)|\,|k|^{-\dim\bar G_v/2}}
{|\bar G_{v_0}(k)|\,|k|^{-\dim\bar G_{v_0}/2}},
\]
where \(\bar G_v\) is the reductive quotient over \(k\), and this depends
only on the data over \(k\). For positions with denominators divisible by
\(p\) the source formula does not apply directly. Extending it requires
identifying the chart fixers `{g | C.Fixes v g}` with stabilizers in the
building and comparing their reductive quotients, including their groups
of components, over the two fields at such positions. Replacing \(v\) by a
point of \(V_d^{(p)}\) in the same facet does not suffice by itself: for a
facet \(\varphi\) open in \(V_d\) and \(v\in\varphi\cap V_d\), §3.7
(p. 1772) gives \(G^0_{d,\varphi}=G^0_{d,v}\) but in general only the
inclusion \(G_{d,\varphi}\subset G_{d,v}\) of full fixers, with equality for
\(v\) in a dense open subset of \(\varphi\cap V_d\).
