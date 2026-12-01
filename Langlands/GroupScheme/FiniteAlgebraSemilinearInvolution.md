# Semilinear anti-involutions on the points of a finite-algebra unit group

This module constructs, from a semilinear anti-involution of a finite algebra,
isomorphisms between the points of its unit group scheme over different
coefficient rings. It is the algebraic input for writing Clozel's involution
`x ↦ σ(x)⁻¹` of a division group over a CM field place by place (module
`Langlands.Shimura.Unitary.DivisionAdelicInvolutionLocal`).

## Data

`SemilinearInvolution k A` (namespace
`Langlands.GroupScheme.FiniteAlgebraUnits`), for a field `k` and a
`k`-algebra `A`, consists of

- a ring automorphism `conj : k ≃+* k` with `conj (conj e) = e`;
- an additive map `σ : A →+ A` with `σ 1 = 1`, `σ (a * b) = σ b * σ a`,
  `σ (e • a) = conj e • σ a` and `σ (σ a) = a`.

With `conj` the conjugation of a quadratic extension this is an involution of
the second kind; with `conj = id` it is a `k`-linear anti-involution.

For commutative `k`-algebras `R`, `R'`, a ring homomorphism `κ : R →+* R'` is
`IsConjCompatible` when `κ (algebraMap k R e) = algebraMap k R' (conj e)` for
all `e : k`.

## Constructions and results

- `tensorMap κ hκ : R ⊗[k] A →+ R' ⊗[k] A` is the additive map
  `y ⊗ a ↦ κ y ⊗ σ a`. It is well defined because `κ (e • y) ⊗ σ a =
  κ y ⊗ σ (e • a)`, both sides being `κ y ⊗ conj e • σ a`.
  It satisfies `tensorMap_one`, `tensorMap_mul` (it reverses products,
  since `R'` is commutative and `σ` reverses products), `tensorMap_tensorMap`
  (two compatible maps inverse on coefficients give inverse tensor maps, as
  `σ` is involutive), `map_tensorMap` (naturality in `k`-algebra maps
  `f : R → S`, `f' : R' → S'` with `f' ∘ κ = κS ∘ f`), and `tensorMap_eq_sum`
  (in the coordinates of a `k`-basis `b` of `A`, extended to `R`, the map
  applies `κ` to the coordinates and sends `b i` to `σ (b i)`).
- `unitsHom hκ : (R ⊗[k] A)ˣ →* (R' ⊗[k] A)ˣ` sends `u` to the unit with
  value `Ψ(u⁻¹)` and inverse `Ψ(u)`, where `Ψ = tensorMap κ hκ`. Since `Ψ`
  reverses products, `Ψ(u⁻¹) = Ψ(u)⁻¹` and `u ↦ Ψ(u⁻¹)` is multiplicative.
  `unitsHom_unitsHom` and `map_unitsHom` are the unit versions of the two
  previous facts.
- For a ring isomorphism `κ : R ≃+* R'`, `isConjCompatible_symm` shows that
  `κ.symm` is again compatible (using `conj ∘ conj = id`), and
  `unitsEquiv κ hκ` is the resulting group isomorphism of unit groups.
- For a basis `b : Module.Basis (Fin d) k A`, `pointsEquiv b κ hκ` is the
  isomorphism of the points of the unit group scheme `groupScheme b` with
  coefficients in `R` and `R'` obtained by conjugating `unitsEquiv κ hκ` with
  the identifications `affinePointsEquiv b` of points with units of the scalar
  extension. `affinePointsEquiv_pointsEquiv` records this description,
  `pointsEquiv_pointsEquiv` gives inverse point maps from inverse coefficient
  maps, and `affinePointMap_pointsEquiv` is naturality: for `k`-algebra maps
  `f : R → S`, `f' : R' → S'` with `f' ∘ κ = κS ∘ f`, the point maps of `f`
  and `f'` intertwine `pointsEquiv b κ hκ` and `pointsEquiv b κS hκS`.
- Topology. If `R ⊗[k] A` and `R' ⊗[k] A` carry the module topologies over
  topological rings `R` and `R'` and `κ` is continuous, `continuous_tensorMap`
  shows that `tensorMap` is continuous (by `tensorMap_eq_sum`, a finite sum
  of continuous coordinate functions composed with `κ` times constants).
  `continuous_pointsEquiv` deduces continuity of `pointsEquiv` for the affine
  point topologies, through the identification
  `affinePointsContinuousEquiv` of the module
  `Langlands.GroupScheme.FiniteAlgebraUnitPointTopology` of points with units
  carrying the unit topology. When `κ⁻¹` is also continuous,
  `pointsContinuousEquiv` packages `pointsEquiv` as an isomorphism of
  topological groups.

## Origin

The construction is the standard extension of scalars of an involution of the
second kind (as in Clozel 1991, §3.1, where the involution acts on
`D^×(𝔸)`), written for an arbitrary compatible coefficient isomorphism so that
the global map and its local components are instances of one construction.
