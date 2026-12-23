# Root lines of a test chart in the geometric lattice

Let `C` be a local Levi datum over the nonarchimedean local field `F`, with separable closure
`K`, normalized additive valuation `ν` on `K`, group `G` over `F` and integral model `C.B` over
`𝒪_F`. Write `G_K` for the base change of `G` to `K` and `kbc` for the identification
`Lie.kernelBaseChangeLinearEquiv F K G K` of the Lie algebra of `G_K` with the Lie kernel of `G`
over `K`. Let `O` be a domain with fraction field `K` whose image in `K` is the set of elements
of nonnegative valuation, with compatible `𝒪_F`-algebra structures. Then `N = C.B.baseChange O K`
is an integral model of `G_K` over `O`.

## Statements

- `LocalLevi.adjoint_mem_geometricLattice_iff`: for an integral point `g ∈ N.integralPoints`
  and a vector `y` of the Lie algebra of `G_K`, `kbc (Ad(g) y)` lies in the geometric lattice
  `C.geometricLattice` if and only if `kbc y` does. Here `Ad(g)` is
  `GroupScheme.adjoint G_K K` evaluated at the coefficient point
  `AffineWeil.sectionsCoeffEquiv K G_K g`.
- `LocalLevi.exists_integral_prod`: if every term of a family `s j` of `K`-points of `G_K` is
  the coefficient point of an integral point of `N`, then so is the product of the terms of
  `s` along any list of indices.
- `TestPinning.smul_root_mem_iff_of_lift`: let `a : TestPinning C` and let `e` be an expansion
  of the pinning data `a.data P` along a word `w`. Suppose every simple lift `a.m.simpleLift j`
  of the Kostant root maps of `a` is the coefficient point of an integral point of `N`. Then for
  every index `b` and every `z ∈ K`, `z • e.chart.root b` lies in `C.geometricLattice` if and
  only if `0 ≤ ν z`.

## Proof

`LocalLevi.adjoint_mem_geometricLattice_iff`: by
`LocalModel.mem_geometricLattice_iff_baseChange` (module `GeometricLatticeBaseChange`), with the
smoothness of `C.B`, the vector `kbc y` lies in the geometric lattice exactly when `y`, regarded
in `GenericLie O G_K`, lies in the Lie lattice `N.lieLattice`. On `GenericLie O G_K` the
action of `Ad(g)` is `GenericLie.adjoint O g` (`GenericLie.adjoint_apply`).
`IntegralModel.adjoint_mem_lieLattice` applied to `g` gives one direction. Applied to `g⁻¹`,
which is integral because the integral points form a subgroup, together with
`GenericLie.adjoint_mul` and `GenericLie.adjoint_one`, it gives the other.

`LocalLevi.exists_integral_prod`: induction on the list. The empty product is the coefficient
point of `1`, and `AffineWeil.sectionsCoeffEquiv` is multiplicative.

`TestPinning.smul_root_mem_iff_of_lift`: the conjugator of the pinning data `a.data P` is `1`,
so the chart root vector `e.chart.root b` is `kbc` of the raw vector
`Ad(∏ⱼ a.m.simpleLift (e.b j)) (a.p.pinning.rootVector (e.b (w.start b)))` of `PinnedData.vector`,
where the product runs over the word `w.word b`. By `LocalLevi.exists_integral_prod` this
product is the coefficient point of an integral point `g` of `N`. Since `kbc` and `Ad(g)` are
`K`-linear, `z • e.chart.root b = kbc (Ad(g) (z • v))` for the simple root vector
`v = a.p.pinning.rootVector (e.b (w.start b))`. By `LocalLevi.adjoint_mem_geometricLattice_iff`,
this lies in the geometric lattice exactly when `z • kbc v` does. The field `a.primitive` states
that `kbc v` is primitive (`LocalModel.Primitive`), that is, `z • kbc v` lies in the geometric
lattice exactly when `0 ≤ ν z`.

## Origin

The argument is the standard fact that the integral points of a smooth integral model act on its
Lie lattice by automorphisms (the adjoint representation of the model). Hence the root vectors
obtained from primitive simple root vectors by integral Weyl representatives are again primitive
in the Lie lattice. These are internal lemmas for the proof of `TestLatticeStatement`.
