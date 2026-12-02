# Uniqueness of the local-field structure on a finite extension

This module proves exactly
`Langlands.Geometry.Building.FiniteExtensionLocalFieldAgreementStatement.{u}`,
stated in `Langlands.Geometry.Building.TameDescent.GaloisAction`. The theorem
is `Langlands.Geometry.Building.finiteExtensionLocalFieldAgreement`.

Let \(F\) be a nonarchimedean local field and \(l/F\) a finite extension, and
give \(l\) a valuative relation `vl`, a topology `tl` and a structure of
nonarchimedean local field (`IsNonarchimedeanLocalField l`) such that
`IsValuationExtension F l` holds: \(\iota(x) \le_v \iota(y) \iff x \le_v y\)
for \(x, y \in F\), where \(\iota = \) `algebraMap F l`. The theorem proves

- `vl = LocalField.FiniteExtension.valuativeRel F l`, the relation of the
  spectral valuation `LocalGalois.spectralValuation F l`, and
- `tl = (LocalField.FiniteExtension.normedField F l).toNormedField.toUniformSpace.toTopologicalSpace`,
  the topology of the spectral norm.

No hypothesis beyond those of the statement is used.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §12.9.1 (printed
p.463, PDF p.494): when the valuation ring of \(k\) is Henselian, the valuation
of \(k\) extends uniquely to any algebraic extension of \(k\), and all these
extensions are denoted by the same letter. The statement is the Lean form of
this uniqueness for a finite extension of a nonarchimedean local field, made
precise as an equality of valuative relations and of topologies. The paired
Markdown of `Langlands.Geometry.Building.TameDescent.GaloisAction` explains the
statement and the classical argument through the Henselian property. The Lean
proof below takes a different route: it does not use the Henselian property,
but the integrality over \(\mathcal O_F\) of the elements of spectral norm at
most \(1\), together with the integral closedness of valuation rings.

## The valuative relation

The relation is handled over an arbitrary complete nontrivially normed
ultrametric field \(K\) and an algebraic extension \(L\) carrying a valuative
relation, under the hypothesis

\[
  \iota(x) \le_v \iota(y) \iff \lVert x\rVert \le \lVert y\rVert
  \qquad (x, y \in K).
\]

Write \(w\) for the spectral valuation `LocalGalois.spectralValuation K L`,
whose value at \(z\) is the spectral norm of \(z\). The results, in the
namespace `Langlands.Geometry.Building.SpectralAgreement`, are as follows.

- `vle_one_of_spectralValuation_le_one`: if \(w(z) \le 1\) then
  \(z \le_v 1\). By `LocalGalois.spectral_integral`, \(z\) is integral over the
  unit ball `LocalGalois.baseIntegers K` of \(K\) (the coefficients of its
  minimal polynomial have norm at most \(1\)). The hypothesis maps this unit
  ball into the valuation ring `(ValuativeRel.valuation L).integer` of \(L\),
  so `IsIntegral.map_of_comp_eq` makes \(z\) integral over that valuation ring.
  A valuation ring contains every element of \(L\) integral over it
  (`Valuation.Integers.mem_of_integral`), so \(z \le_v 1\).
- `vlt_one_of_spectralValuation_lt_one`: if \(w(z) < 1\) then \(z <_v 1\).
  Choose \(c \in K\) with \(0 < \lVert c\rVert < 1\) and \(m\) with
  \(w(z)^m < \lVert c\rVert\). Since \(w(\iota(c)) = \lVert c\rVert\)
  (`spectralNorm_extends`), \(w(z^m/\iota(c)) \le 1\). The previous item gives
  \(z^m \le_v \iota(c)\), and the hypothesis gives \(\iota(c) <_v 1\). So
  \(z^m <_v 1\), which forces \(z <_v 1\).
- `vle_one_iff_spectralValuation_le_one`: \(z \le_v 1 \iff w(z) \le 1\). If
  \(z \le_v 1\) but \(w(z) > 1\), then \(w(z^{-1}) < 1\), so
  \(z^{-1} <_v 1\) by the previous item, that is \(1 <_v z\), a contradiction.
- `eq_ofValuation_spectralValuation`: the valuative relation of \(L\) equals
  `ValuativeRel.ofValuation w`. By the previous item and
  `Valuation.isEquiv_iff_val_le_one`, the canonical valuation of the relation
  is equivalent to \(w\), so both relations compare elements in the same way.

For the theorem, \(K\) is \(F\) with the norm `LocalGalois.localNormedField F`,
which is complete and ultrametric (`LocalGalois.localNormedField_complete`,
`LocalGalois.localNormedField_ultrametric`). The hypothesis above is
`IsValuationExtension F l` combined with `LocalGalois.localNormedField_le`,
which says that the norm of \(F\) orders elements as the valuation of \(F\)
does. The relation `LocalField.FiniteExtension.valuativeRel F l` is by
definition `ValuativeRel.ofValuation (LocalGalois.spectralValuation F l)`, so
`eq_ofValuation_spectralValuation` gives the first equation.

## The topology

`topology_eq_of_isValuativeTopology` proves that two topologies on a ring that
are both valuative for one valuative relation are equal: the field
`IsValuativeTopology.mem_nhds_iff` describes the neighbourhoods of every point
through the relation alone, so the neighbourhood filters agree
(`TopologicalSpace.ext_nhds`).

The topology `tl` is valuative for `vl`, because `IsValuativeTopology` is a
parent of `IsNonarchimedeanLocalField`. The spectral topology is valuative for
`LocalField.FiniteExtension.valuativeRel F l`, by
`LocalField.FiniteExtension.isLocalField`. After rewriting with the first
equation both are valuative for `vl`, which gives the second equation.
