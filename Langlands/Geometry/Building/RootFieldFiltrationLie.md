# Lie vectors of root filtration groups in root-field coordinates

Lean module: `Langlands.Geometry.Building.RootFieldFiltrationLie`.

Let `k` be a field with a surjective discrete valuation `v` whose valuation ring is Henselian,
`G` a connected reductive group over `k`, `i = f ≫ j` a maximal split torus whose centralizer is
the maximal torus `j : T → G`, split by a finite Galois extension `L/k`, and `a` a relative root
without higher multiples. Such a root is of type R1 or of type R3 in the sense of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.1, p. 697. Let `k_β` be the
field of definition of a root `β` of `T_L` over `a`. A Chevalley–Steinberg system (Notation
2.6.11 and Construction 2.9.16) identifies `U_a` with one of the following:

- for type R1, the Weil restriction `R_{k_β/k} 𝔾_a`;
- for type R3, the Weil restriction `R_{k_β/k} R⁰_{k'/k_β} 𝔾_a` of the trace-zero line `k'⁰` of a
  separable quadratic extension `k'/k_β` (§C.1, p. 697). A choice of basis `η` of the
  one-dimensional `k_β`-vector space `k'⁰` gives the additive coordinate `x ↦ η x` from `k_β` to
  `k'⁰`, and it shifts valuations by the constant `ω(η)` (§C.3, pp. 698–699).

In both cases the root filtration of Definition 6.1.20 (p. 207) is, in an additive coordinate
with values in `k_β`, given by the valuation of `k_β` up to a constant shift. The Library
provides such coordinates for every relative root without higher multiples
(`rootFieldCoordinatesOfOrbit`). The shifted-filtration identity
`exists_filtration_eq_additiveRootFiltration` is in the module `RootFieldDescentValue`.

This module states the result for the intrinsic Lie vectors of root points
(`RelativeRoot.rootPointLieEquiv`): a point of `U_a(k)` lies in `U_{a,y,r}` exactly when its Lie
vector corresponds, under the `k`-linear identification of `k_β` with the weight space `𝔤_a`
(`rootOrbitFieldWeightSpaceLinearEquiv`), to an element of valuation at least `r − c`, for a
constant `c` depending on the point `y`.

- `exists_rootPointLieEquiv_filtration_iff k L f j v hv hH hG hj hS hi hjc hcent hT hjL ha hhigh β hβ horbit D C hD y`:
  for an `ω`-compatible apartment class `D` and a root `β` of `T_L` whose Galois orbit is the fibre
  of `a`, there is `c : ℝ` with
  `g ∈ D.filtration y a r ↔ (rootOrbitFieldWeightSpaceLinearEquiv …).symm (rootPointLieEquiv … g) ∈ henselianSeparableDepthLattice v hH (rootOrbitField k L j β) (r − c)`
  for every `r` and every point `g` of `U_a(k)`.

  Proof: the Library's `exists_filtration_eq_additiveRootFiltration` writes the filtration as the
  additive filtration of the root-field coordinates `rootFieldCoordinatesOfOrbit` shifted by `c`.
  These coordinates are, by definition, the identification `rootOrbitFieldWeightSpaceLinearEquiv`
  followed by the inverse of `rootPointLieEquiv`; `additiveRootValue_coordinate` evaluates the
  additive root value of a coordinate point as the valuation of its field coordinate.
- `exists_rootPointLieEquiv_filtration_iff'`: the same for a maximal split torus `i` given with a
  factorization `f ≫ j = i`, with the field, its separability and finiteness over `k`, and the
  linear identification packaged existentially.
