# Congruence subgroups of the restricted unitary lattice models

Module `Langlands.GroupScheme.Examples.SU3RootUnitaryWeilCongruence`, namespace
`Langlands.GroupScheme.SU3Root`. All declarations are at an arbitrary universe `u`.

Throughout, `L / K` is a separable quadratic extension, `U_{L/K}` is the unitary parameter
group with rational points `(u, v)` (`rationalParameters K L`), and the integral charts,
lattice charts and their restrictions are those of the modules
`SU3RootUnitaryIntegralChart`, `SU3RootUnitaryIntegralModel`,
`SU3RootUnitaryCanonicalWeilModel` and `SU3RootUnitaryCanonicalWeilPoints`.

## Statements

- `fieldPoint_mul_eq D D' c hbasis hcenter htrace a b`: for coordinate data `D`, `D'` of
  `L / k` indexed by `I` and `c ∈ k`, if every basis vector of `D'` is `c` times that of `D`,
  the central generator of `D'` is `c` times that of `D` and the trace-one elements agree, then
  `fieldPoint D (c a) (c b) = fieldPoint D' a b`.
- `IntegralChart.affinePointMap_ofId_eq_one_iff C J y`: for an integral chart `C` over a
  domain `O` with fraction field `K`, an ideal `J` of `O` and an integral section `y` of the
  chart model `C.model`, the image of `y` in `C.group(O / J)` is the identity if and only if
  all its bilinear coordinates (`C.integralCoordinatesEquiv y`, vector part and scalar part)
  lie in `J`.
- `IntegralChart.mem_congruenceKernelAt_canonicalWeilModel_iff A F O K L C n x`: let `A` be a
  local domain with fraction field `F` and `O` a finite projective `A`-algebra, compatibly
  with `F → K`. An integral section `x` of the restricted chart model
  `C.canonicalWeilModel A F O K L` lies in the `n`-th congruence kernel if and only if its
  chart coordinates (`C.canonicalWeilIntegralCoordinatesEquiv`) lie in `𝔪_A^n O`.
- `IntegralChart.mem_congruenceSubgroupAt_canonicalWeilModel_iff A F O K L C n g`: a rational
  point `g` of the restriction of `U_{L/K}` lies in the `n`-th congruence subgroup of the
  restricted chart model if and only if its parameter
  (`canonicalWeilRationalPointsEquiv A F O K L g`) is `fieldPoint C.data a b` for some
  coordinates `a`, `b` in `𝔪_A^n O`.

For the next statements `ω` is a valuation on `L` with `hω : IsRamifiedQuadraticValuation K L ω`,
`ϖ = hω.baseUniformizer` and `O` the valuation integers of `K` (`hO : IsValuationIntegers O K ω`).

- `IsRamifiedQuadraticValuation.latticeBasis_add_int hω r m i` and
  `latticeCenter_add_int hω s m` (for `m ∈ ℤ`): the lattice basis at depth `r + m` is `ϖ^m`
  times the lattice basis at depth `r`, and the central generator at depth `s + m` is `ϖ^m`
  times the one at depth `s`.
- `IsRamifiedQuadraticValuation.fieldPoint_latticeData_add_int hω r s m a b`: the field point
  of `latticeData r s` with coordinates `(ϖ^m a, ϖ^m b)` is the field point of
  `latticeData (r + m) (s + m)` with coordinates `(a, b)`.
- `IsRamifiedQuadraticValuation.mem_span_singleton_iff_zpow_mul hω hO t m ht a`: if
  `ω(t) = m`, then `a ∈ t O` if and only if `a = ϖ^m a'` in `K` for some `a' ∈ O`.
- `IsRamifiedQuadraticValuation.exists_fieldPoint_span_iff hω hO r s hs t m ht p`: if
  `s ≤ 2r` and `ω(t) = m`, a parameter `p` is the field point of `latticeData r s` with
  coordinates in `t O` if and only if `p ∈ X(K)_{r+m} · Z(K)_{s+m}`
  (`hω.filtrationProduct (r + m) (s + m)`).
- `IsRamifiedQuadraticValuation.congruenceSubgroupAt_canonicalWeilLatticeModel A F O K L hω hO
  r s hs n t m hJ ht`: if `s ≤ 2r`, `𝔪_A^n O = t O` and `ω(t) = m`, then the `n`-th congruence
  subgroup of the restricted lattice model `R_{O/A} X_{r,s}`
  (`hω.canonicalWeilLatticeModel A F O K L hO r s`) equals the integral-point group of
  `R_{O/A} X_{r+m,s+m}`.

## Mathematical origin

The models `X_{r,s}` are the smooth integral models of `U_{L/K}` with integral points
`X(K)_r · Z(K)_s` of Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023),
Proposition C.5.1 and Lemma C.4.2 (printed pp. 700–704), literature ID
`kaletha-prasad-2023-bruhat-tits-new-approach`. The last statement is the computation of
their congruence subgroups: in the coordinates of `X_{r,s}` (KP Lemma C.4.2) a point is
trivial modulo `t` exactly when its coordinates are divisible by `t`, and divisibility by
`ϖ^m` shifts both depths by `m`. The statement here is written for this Library's lattice
charts and their restrictions.

## Proof

1. `fieldPoint_mul_eq` compares the two coordinates of the field points directly
   (`first_fieldPoint`, `second_fieldPoint`).
2. For `affinePointMap_ofId_eq_one_iff`, the image of `y` over `O / J` is `y` precomposed with
   `Spec (O / J) → Spec O`. The Library's bijection `BilinearCoordinate.pointsEquiv` is natural
   (`BilinearCoordinate.pointsEquiv_naturality`), so the image has coordinates the reductions
   of the coordinates of `y`, and it is the identity exactly when they vanish in `O / J`. The
   reduction of a global function is computed through `identitySectionsEquiv` and
   `Corepresented.affineSectionsAlgEquiv`, using that two `O`-algebra maps out of `O` agree.
3. `mem_congruenceKernelAt_canonicalWeilModel_iff` combines
   `IntegralModel.AffineWeilGeneric.mem_congruenceKernelAt_iff` (module
   `AffineWeilCongruence`) with step 2 for `J = 𝔪_A^n O`.
   `mem_congruenceSubgroupAt_canonicalWeilModel_iff` follows with
   `canonicalWeilRationalPointsEquiv_integralPointMap` and the coordinate bijection
   `canonicalWeilIntegralCoordinatesEquiv`.
4. The lattice shifts follow from `latticeBasis_eq_mul` and `latticeCenter_eq_mul`, because the
   exponents are differences of integer parts and `⌈x + m⌉ = ⌈x⌉ + m`
   (`Int.ceil_add_intCast`); `fieldPoint_latticeData_add_int` is step 1 for these data, whose
   trace-one elements agree.
5. For `mem_span_singleton_iff_zpow_mul`, `u = ϖ^{-m} t` and `u⁻¹` have valuation `0`, so both
   lie in `O`, and `t = ϖ^m u`.
6. `exists_fieldPoint_span_iff`: `ω(t) = m ≥ 0` because `t ∈ O`, so `s + m ≤ 2(r + m)` and the
   Library's form of KP Lemma C.4.2 (`exists_fieldPoint_iff`) at depths `(r + m, s + m)`
   applies. Steps 4 and 5 translate coordinates in `t O` at depths `(r, s)` into integral
   coordinates at depths `(r + m, s + m)` and back.
7. `congruenceSubgroupAt_canonicalWeilLatticeModel`: rewrite the integral points of
   `R_{O/A} X_{r+m,s+m}` by `mem_integralPoints_canonicalWeilLatticeModel_iff`, the congruence
   subgroup by step 3 (the chart data of `latticeChart r s` are `latticeData r (min s (2r))`,
   which is `latticeData r s` for `s ≤ 2r`), and conclude with step 6.
