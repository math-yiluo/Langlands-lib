# Componentwise criteria in the similitude group

Let `C` be a similitude model over the multiplier algebra `S`, with group `C.G`, componentwise
realization `C.toPi : C.G →* ∏_w GL_n(B_w)` and twist `C.twistPi` of families (the conjugate
inverse transpose about the antidiagonal form, read at the conjugate index). An element is
*twist-fixed* if `C.twistPi (C.toPi g) = C.toPi g`; this holds for elements of multiplier `1`
(`twistPi_toPi_of_multiplier_eq_one`), for the elements of the upper unipotent radical `C.N`
(`twistPi_toPi_of_mem_N`), and is stable under products and inverses (`twistPi_toPi_mul`,
`twistPi_toPi_inv`).

For a twist-fixed element the component at `w̄` is determined by the component at `w`:
`(g_w)_{ij} = c_w(((g_w̄)⁻¹)_{j̄ ī})` with `ī = n - 1 - i` (`toPi_entry_of_twistPi`). Hence
properties of the component at `w` pass to `w̄`:

* `toPi_bar_mem_upperUnipotent`, `toPi_bar_mem_lowerUnipotent`: upper (lower) unipotent;
* `toPi_bar_eq_one`, `toPi_bar_isDiag`: identity, diagonal;
* `toPi_bar_mem_integralMatrices`: integral with integral inverse (using that `c_w` preserves
  valuation rings, `LocalField.valuation_le_one_map_iff`);
* `toPi_bar_eq_of_eq`: two twist-fixed elements with equal components at `w` have equal
  components at `w̄`.

Membership criteria for a twist-fixed element whose components away from `{w, w̄}` are `1`:

* `mem_N_of_component`: in `C.N` if the component at `w` is upper unipotent;
* `mem_oppositeRadical_of_component`: in `C.oppositeRadical` if it is lower unipotent;
* `mem_T_of_component`: in the torus `C.T` if it is diagonal;
* `mem_K_of_component`: in the hyperspecial level `C.K` if it is integral with integral
  inverse, where `mem_K_iff_integralMatrices` states that `g ∈ C.K` exactly when every component is integral
  with integral inverse.

`mem_N_of_components` gives membership in `C.N` of a twist-fixed element whose components are
upper unipotent at `w` and at every index other than `w, w̄`.

`N_inf_oppositeRadical` proves `C.N ∩ C.oppositeRadical = 1`.

`continuous_of_twistPi` is a continuity criterion: a map `f : X → C.G` with twist-fixed values
is continuous if for every index `v` the component of `f` at `v` or at `v̄` is continuous (the
component at `v` is then the conjugate inverse transpose of the one at `v̄`, which is
continuous since `c_v` and inversion of units are).
