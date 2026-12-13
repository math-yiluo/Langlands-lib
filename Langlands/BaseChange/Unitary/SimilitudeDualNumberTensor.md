# Dual numbers in similitude tensor coordinates

The tensor algebra \((S[\epsilon])\otimes_k A\) is the dual-number ring of
\(S\otimes_k A\). Distributing the tensor product over the two additive
coordinates gives the equivalence. The multiplication rule on pure tensors
agrees in both coordinates, and additivity extends it to all tensors.

Reduction and the constant section become projection to the first coordinate
and inclusion with zero second coordinate. The induced involution acts on
each coordinate by the base-changed involution. These identities use the
coefficient maps in `AlgebraInvolution` and the square-zero multiplication
rule in `Mathlib.Algebra.DualNumber`.
