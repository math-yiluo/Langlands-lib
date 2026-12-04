# Heisenberg chart points over commutative algebras

Let `U` be the root group of a multipliable relative root `a` over a field `k`, with a
Heisenberg normal form `N`: vector coordinates `e` on `V = U / U_{2a}`, vector
coordinates `e'` on the doubled root group `U_{2a}`, and the chart point
`incl(z) · sec(v)` built from a section `sec` of `U → V`. This module evaluates the chart
over arbitrary commutative `k`-algebras.

- `algebraChartPoint`: for a commutative `k`-algebra `T` and coordinates `v` on `V` and
  `z` on `U_{2a}` with values in `T`, the chart point `incl(z) · sec(v)` as a `T`-point of
  `U`.
- `affineMap_algebraChartPoint`: these points are natural in `T`. A `k`-algebra map
  `f : T → T'` sends the point with coordinates `(v, z)` to the point with coordinates
  `(f ∘ v, f ∘ z)`.
- `algebraChartPoint_self`: over `T = k` they are the rational chart points `chartPoint`,
  under the identification of rational points with `k`-points.
- `affineMap_algebraChartPoint_dualNumber`: for a bilinear commutator pairing, the
  polynomial curve over `k[X]` with coordinates `(v X, z X + q X²)` evaluates at
  `X = ε b` in the dual numbers to the first-order chart point with coordinates
  `(ε b v, ε b z)`. The quadratic term vanishes because `ε² = 0`.
- `map_eq_map_lieOf_of_val`: let `ψ : W → U` and `j' : U → H'` compose to `f`. If a
  tangent vector `X` of `W` is sent by `ψ` to the first-order chart point with
  coordinates `(ε v, ε c)`, then the differential of `f` sends `X` to the image of the
  chart tangent `lieOf v c` under the differential of `j'`. The two sides may be taken
  with different coefficient rings, since both are determined by the underlying
  dual-number point.

The coordinate description of the Heisenberg chart is that of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Appendix C, for the unitary root groups
of §C.4.
