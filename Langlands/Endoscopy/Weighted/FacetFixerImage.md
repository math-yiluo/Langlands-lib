# Volumes of full fixers from grade kernels and their images

This module computes the mass of the full fixer of a position, in one
field, as the number of elements of its image in the permutations of the
common grades times the mass of its grade kernel, and deduces the comparison
of `FixerVolumeStatement` (module `FacetFixerVolume`) for charts containing
maximal split tori, and from it `LeviMassStatement` (module
`FacetLeviMass`). It states two statements, `GradeKernelOpenStatement` and
`FixerImageCardStatement`, and does not prove them; the other results are
proved from them and from the statements named below.

## Source

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5. In §4.1
(p. 1776), for a point \(v\) of \(V_d^{(p)}\) (coordinates with
denominators prime to \(p\), §§1.3 and 3.2), the mass of the stabilizer
\(G_{d,v}\) is \(|\bar G_{d,v}|\,q^{-\dim(\bar G_{d,v})/2}\), where
\(\bar G_{d,v}\) is the reductive quotient over the residue field
\(\mathbb F_q\). The route of this module has the same shape: a finite
factor, the number of elements of a finite group attached to the residue
field, times a factor depending only on the size of the grade of depth zero.
The finite factor here is the image of the full fixer in the permutations of
all common grades, and the second factor comes from the mass of the grade
kernel (`GradeKernelVolumeStatement`, module `FacetHeightLawInputs`). The
use in the proof of Proposition 6.9 (p. 1807, formula (14)) is described in
`FacetFixerVolume.md`.

`GradeKernelOpenStatement` and `FixerImageCardStatement` are not statements
of the source. Both are asserted at every rational point satisfying the root
equations of `t.Position` (module `FacetChart`), with no condition on
denominators, so also outside \(V_d^{(p)}\).

## Contents

- `GradeKernelOpenStatement`: for a chart `C` over a nonarchimedean local
  field, normalized by words `w` and realizing a transport `t`, under
  `WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`, for
  coordinates `f` and a position `z` of `t`, the grade kernel
  `f.gradeKernel` at `z` (module `FacetHeightLawInputs`: the elements of the
  full fixer `C.fixer z` acting trivially on every grade `t.grade z d`) is
  open in the rational points of `C.G`, for the topology
  `rationalPointTopology`.
- `FixerImageCardStatement`: for two such charts `C`, `C'` over fields `F`,
  `F'` with the same residue field, normalized by the same words, realizing
  the same transport `t`, and containing maximal split tori
  (`Chart.MaxApartment`, module `FacetMotion`), for coordinates `f`, `f'`
  and a position `z` of `t`, the images `(f.gradePerm _).range` and
  `(f'.gradePerm _).range` of the two full fixers in
  `(d : ℚ) → Equiv.Perm (t.grade z d)` have the same `Nat.card`.
- `Chart.Coordinates.gradeKernel_le`: the grade kernel lies in the full
  fixer.
- `Chart.Coordinates.relIndex_gradeKernel`: the index of the grade kernel in
  the full fixer is `Nat.card` of the image of the full fixer in the
  permutations of the grades.
- `Chart.Coordinates.card_range_ne_zero`: if the grade kernel is open and
  the full fixer compact, this image is finite and nonempty, so its
  `Nat.card` is not zero.
- `Chart.Coordinates.measureReal_fixer`: under the same hypotheses, for a
  left invariant measure `μ`, the mass of the full fixer is `Nat.card` of the
  image times the mass of the grade kernel.
- `fixer_volume_mul`: in one field, from `GradeKernelVolumeStatement` and
  `GradeKernelOpenStatement`, for a chart with a base `G₀ : C.Base s` at some
  position `s` and an integral model `M₀` whose integral points are the full
  fixer of a position `v₀`, the mass `X` of the full fixer of a position `v`
  for `RationalLie.groupHaar M₀` satisfies
  \(X\cdot n_{v_0}\sqrt{|g_v|}=n_v\sqrt{|g_{v_0}|}\), where \(n_z\) is
  `Nat.card` of the image of the full fixer of \(z\) in the permutations of
  the grades and \(g_z\) is the grade `t.grade z 0` of depth zero.
- `fixerVolume_of_gradeKernels`: under the hypotheses of
  `FixerVolumeStatement`, together with `C.MaxApartment` and
  `C'.MaxApartment`, the conclusion of `FixerVolumeStatement` follows from
  `GradeKernelVolumeStatement` and `GradeKernelOpenStatement` over both
  fields, `FixerImageCardStatement` and `FacetSpecialStatement` (module
  `FacetSpecial`).
- `leviMass_of_gradeKernels`: `LeviMassStatement` follows from
  `GradeKernelVolumeStatement` and `GradeKernelOpenStatement` over both
  fields, `FixerImageCardStatement`, `FacetSpecialStatement`, and
  `LeviFixesStatement` (module `FacetLeviFixes`) and
  `SubsystemTransportStatement` (module `FacetSubsystem`) over both fields.

## Proofs

`relIndex_gradeKernel`: the grade kernel is the image in the rational points
of the kernel of `f.gradePerm` on the full fixer, so its relative index is
the index of that kernel (`Subgroup.comap_map_eq_self_of_injective`), which
is `Nat.card` of the range (`Subgroup.index_ker`). `card_range_ne_zero`: an
open subgroup has finite index in a compact subgroup, since the quotient of
a compact group by an open subgroup is finite
(`Subgroup.quotient_finite_of_isOpen`). `measureReal_fixer`: the full fixer
is the disjoint union of finitely many left translates of the open, hence
measurable, grade kernel (`HarishChandraSchwartz.measure_eq_relIndex_mul`).

`fixer_volume_mul`. Let \(\mu\) be `RationalLie.groupHaar M₀`, so the full
fixer of \(v_0\) has mass one (`RationalLie.groupHaar_self`), and let
\(\nu\) be `RationalLie.groupHaar G₀.model`. The full fixers of \(v\) and
\(v_0\) are open and compact (`fullFixerTopology`, module
`FacetFixerOpenCompact`) and their grade kernels \(K_v\), \(K_{v_0}\) are
open (`GradeKernelOpenStatement`). By `measureReal_fixer`,
\(\mu(\mathrm{Fix}_v)=n_v\,\mu(K_v)\) and \(1=n_{v_0}\,\mu(K_{v_0})\).
`GradeKernelVolumeStatement` gives
\(\nu(K_v)\sqrt{|g_v|}=\nu(K_{v_0})\sqrt{|g_{v_0}|}\). Two Haar measures
agree on open sets up to the factor `Measure.haarScalarFactor μ ν`
(`Measure.measure_isHaarMeasure_eq_smul_of_isOpen`), so the same identity
holds for \(\mu\). Combining the four identities gives the claim.

`fixerVolume_of_gradeKernels`. `FacetSpecialStatement` gives a position
\(s\) of `t` with bases of both charts at \(s\). `fixer_volume_mul` in each
field, with the coordinates `Chart.Realizes.coordinates` (module
`FacetQuotients`), gives \(X\cdot n_{v_0}\sqrt{|g_v|}=n_v\sqrt{|g_{v_0}|}\)
and \(X'\cdot n'_{v_0}\sqrt{|g_v|}=n'_v\sqrt{|g_{v_0}|}\).
`FixerImageCardStatement` at \(v_0\) and at \(v\) gives \(n_{v_0}=n'_{v_0}\)
and \(n_v=n'_v\). The factor \(n'_{v_0}\) is not zero by
`card_range_ne_zero`, and \(|g_v|\) is not zero because the grade is finite
(`finiteGrade`, module `FacetFiniteGradeProof`) and nonempty; cancelling
gives \(X=X'\).

`leviMass_of_gradeKernels` follows the proof of `leviMass_of_fixerVolume`
(module `FacetFixerVolume`): `SubsystemTransportStatement` gives a common
transport of the two Levi charts, `LeviFixesStatement` identifies the Levi
masses at the identity with the masses of the full fixers of \(v\) in the
Levi charts and the integral points of the Levi models with the full fixers
of \(v_0\), and `fixerVolume_of_gradeKernels` is applied to the Levi charts.
These contain maximal split tori by `Chart.Restricts.maxApartment` (module
`FacetApartmentRestriction`), since the charts of the inherited data have a
base at \(v_0\) and so contain one (`Chart.Special.maxApartment`).

## Scope

`GradeKernelVolumeStatement` is stated for a chart with a base, a special
position with an integral model whose integral points are its full fixer.
Its identity does not change when the Haar measure is rescaled, and the
base serves here only to apply it. Bases are obtained from
`FacetSpecialStatement`, which assumes that both charts contain maximal
split tori. `fixerVolume_of_gradeKernels` therefore has the hypotheses
`C.MaxApartment` and `C'.MaxApartment`, which `FixerVolumeStatement` does
not have, and this module does not prove `FixerVolumeStatement`; it proves
`LeviMassStatement`, where the hypotheses hold.

The normalization is anchored at the full fixer of \(v_0\) itself, through
`FixerImageCardStatement` at \(v_0\). No reduction of the full fixer onto a
residual group over the residue field is used.

Without the openness of the grade kernels the computation of masses by
indices fails: a subgroup of finite index in a compact group need not be
measurable, and if the image of the full fixer were infinite its `Nat.card`
would be zero.

## The two statements

The following are the expected arguments for the two statements; this
module does not carry them out.

`GradeKernelOpenStatement`. At depth \(d\) the coordinate lattice of \(z\)
bounds the toral coordinates by \(d\) and the root coordinate of \(a\) by
\(d - z(a)\) (`rootDepth`, module `FacetChart`). These bounds differ from
\(d\) by amounts bounded independently of \(d\). An element of the full
fixer close enough to the identity should therefore move every element of
every coordinate lattice of \(z\) by an element of the strict lattice of the
same depth, and so act trivially on every grade. As the full fixer is open,
the grade kernel would then contain a neighbourhood of the identity, and a
subgroup containing one is open.

`FixerImageCardStatement`. The image is the quotient of the full fixer by
its grade kernel. In the setting of §4.1 the corresponding finite factor is
\(|\bar G_{d,v}|\), the number of rational points of a group over the
residue field. The statement asserts that the number of elements of the
image depends only on the common data of the two charts, at every
position, also outside \(V_d^{(p)}\).
