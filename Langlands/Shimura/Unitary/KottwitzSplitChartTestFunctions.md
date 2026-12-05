# The test function `φ_j` of a split chart in factor coordinates

Let `c` be an unramified chart of size `r + 1` above a prime `p` at which every place of `E`
splits in `K`, and `D` a test datum with unramified extension `L` of `ℚ_p`. The module
`KottwitzSplitChartCoordinates` identifies the group of the test datum with
`Π_{w upper} GL_{r+1}(K_w ⊗[ℚ_p] L) × GL_1(L)` (`extensionCoordinatesMulEquiv`, components
`upperFactor` and `D.multiplierFactor`). For each upper place `w`, factor data `F w`
(`SplitFactorData`, module `KottwitzSplitChartMeasureNormalization`) give twisted coordinates
`κ_w : GL_{r+1}(K_w ⊗[ℚ_p] L) ≃ Π_{s ≤ m_w} GL_{r+1}(L'_w)` in a factor field `L'_w`
(`cyclicProductGLCoordinates`).

The test function of the datum is `φ_j = 1_{J t J}` (`TestDatum.phi`, read as a complex function
by `complexHeckeFunction`), with `J = D.extensionSubgroup` and `t = D.representative` the Hodge
representative. This module writes `φ_j` as a product of indicators of double cosets in the
spherical Hecke algebras of the factor fields and of `GL_1(L)`.

## Statements

- `complexHeckeFunction_phi_apply`: `φ_j(δ) = 1` if `δ = a t b` for some `a, b ∈ J`, and
  `φ_j(δ) = 0` otherwise. It holds for every chart and test datum. The proof unfolds the double
  coset element of the level Hecke algebra (`LevelHecke.heckeElement_apply`). Its value at `δ` is
  `1` exactly when the coset `δ J` lies in the `J`-orbit of `t J`.
- `factorCoordinates D hsplit F w δ`: the twisted coordinates `κ_w(δ_w)` of the component of `δ`
  at the upper place `w`. They are multiplicative (`factorCoordinates_mul`), and so is the
  multiplier coordinate (`multiplierFactor_mul`).
- `factorTestFunction D hsplit F w s`: the indicator of the double coset of `κ_w(t_w)_s` under
  `GL_{r+1}(O_{L'_w})`, as an element of `SphericalHeckeAlgebra (L'_w) r`
  (`Hecke.HeckeAlgebra.Corner.doubleCoset` for the normalized measure `sphericalHaar`).
  `multiplierTestFunction D`: the indicator of the double coset of the multiplier coordinate
  of `t` under `GL_1(O_L)`, in `SphericalHeckeAlgebra L 0`. The lemmas
  `factorTestFunction_apply` and `multiplierTestFunction_apply` give their values as these
  indicators (`doubleCoset_apply_of_mass_one`, since the spherical subgroup has mass one).
- `doubleCoset_iff_factorCoordinates`: `δ ∈ J t J` exactly when, for every upper place `w` and
  every `s`, `κ_w(δ_w)_s` lies in the double coset of `κ_w(t_w)_s` under `GL_{r+1}(O_{L'_w})`, and
  the multiplier coordinate of `δ` lies in the double coset of that of `t` under `GL_1(O_L)`.
  - Forward: the coordinates of `a` and `b` are multiplicative and lie in the spherical
    subgroups (`mem_extensionSubgroup_iff_factorCoordinates`).
  - Backward: the witnesses chosen coordinatewise are assembled into points `a, b` of the
    group through the inverse coordinates. They lie in `J` by the same membership criterion,
    and `δ = a t b` holds because the coordinates are injective.
- `complexHeckeFunction_phi_eq_prod`: for all `δ`,

  `φ_j(δ) = (Π_{w upper} Π_{s ≤ m_w} factorTestFunction_{w,s}(κ_w(δ_w)_s)) ·
  multiplierTestFunction(mult(δ))`.

  All factors take the values `0` and `1`. The left side is `1` exactly when every factor on the
  right is `1`, by the previous item.

## Sources

The test function `φ_j` is the one of Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §5, the characteristic function of the
double coset of the Hodge representative (module `KottwitzLocalTestDatum`). Its factorization
at a split prime follows no specific published proof. It is derived from the coordinates and
the level descriptions of the modules named above.
