# Compact-open Hecke corners on a finite product

## Setting

The index type `ι` is finite. Each factor `G i` is a topological group with second-countable topology, carrying its Borel σ-algebra and a σ-finite Haar measure `μ i` in Mathlib's sense (left invariant, finite on compact sets, positive on nonempty open sets). Each factor has a chosen open subgroup `U i` that is compact. The product group `∀ i, G i` carries the product measure `Measure.pi μ`, and its Hecke algebra is the convolution algebra of locally constant compactly supported complex functions (`HeckeAlgebra`, from `Langlands/Representation/Hecke/Convolution.lean`). The Hecke corner `HeckeAlgebra.Corner μ K` of a compact open subgroup `K` consists of the `K`-bi-invariant functions; its unit is the indicator of `K` divided by the volume of `K`. The star operation on a corner is the one of `Langlands/Representation/Hecke/UnimodularStar.lean`, pointwise complex conjugation composed with inversion.

No Hausdorff hypothesis is part of this setting. It is added only where stated below.

## The product subgroup and pure tensors

`piOpenSubgroup U` is the product of the chosen open subgroups, an open subgroup of the product group because the index type is finite. It is defined for arbitrary open subgroups; `isCompact_piOpenSubgroup` shows that it is compact when every `U i` is compact.

`cornerPiTensor` sends a family `a i` of elements of the corners of `(G i, μ i, U i)` to the pure tensor `x ↦ ∏ i, a i (x i)`, an element of the corner of the product group for the product subgroup. `cornerPiTensor_mul` shows that the pure tensor of the coordinatewise convolutions is the convolution of the pure tensors; this is Fubini's theorem for the finite product measure (`integral_fintype_prod_eq_prod`). `cornerPiTensor_star` shows that the pure tensor of the coordinatewise stars is the star of the pure tensor. Neither uses a normalization of the measures.

## Volume one

The remaining declarations assume `μ i (U i) = 1` for every `i`. Then the product subgroup has product measure one, and `cornerPiTensor_one` shows that the pure tensor of the local corner units is the unit of the product corner.

With decidable equality on `ι`, `cornerPiCoordinate i` inserts an element of the corner at the coordinate `i` and the corner units at the other coordinates. It is a homomorphism of complex algebras from the corner of `(G i, μ i, U i)` to the product corner. `cornerPiCoordinate_star` shows that it commutes with the star, and `integral_norm_cornerPiCoordinate` shows that the integral of the pointwise norm of the image against the product measure equals the integral of the pointwise norm of the original function against `μ i`. `algHom_cornerPiTensor` shows that every algebra homomorphism `χ` from the product corner to `ℂ` evaluates a pure tensor as the product over `i` of the values of `χ` on the coordinate insertions of its factors.

## Commutativity

`FiniteProductCornerCommutativeStatement μ U hU` is the proposition: if `μ i (U i) = 1` for every `i` and every corner of `(G i, μ i, U i)` is commutative, then the corner of the product group for the product subgroup is commutative. The proposition is stated in the setting above, without a Hausdorff hypothesis.

`finiteProductCornerCommutative` proves this proposition under the additional hypothesis that every factor `G i` is Hausdorff. The file does not prove the proposition for non-Hausdorff factors. The Hausdorff hypothesis enters through `SchwartzBruhat.span_piTensor` of `Langlands/HarmonicAnalysis/SchwartzBruhatPiTensor.lean`, which says that the pure tensors of locally constant compactly supported functions span all such functions on a finite product of Hausdorff spaces. Consequently a linear functional that is nonzero on some test function on the product is nonzero on some pure tensor.

The proof runs as follows. The corner projection convolves a test function with the unit on both sides; by the volume-one hypothesis and the convolution formula it carries a pure tensor of test functions to the pure tensor of their local corner projections, and it fixes every element of the corner. Suppose two elements `f` and `g` of the product corner had commutator nonzero at a point `x`. For fixed `g`, the value at `x` of the commutator of the corner projection of a test function with `g` is a linear functional of the test function that is nonzero at `f`, so it is nonzero at a pure tensor, whose corner projection is a pure tensor `a₀` of local corner elements. Repeating the argument in the other variable with `a₀` fixed gives a second pure tensor of local corner elements whose commutator with `a₀` is nonzero at `x`. By `cornerPiTensor_mul` and commutativity of each factor's corner, two pure tensors of local corner elements commute, a contradiction.
