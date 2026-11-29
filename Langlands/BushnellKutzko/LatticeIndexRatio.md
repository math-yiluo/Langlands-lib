# Ratios of relative indices of commensurable additive subgroups

Bushnell–Kutzko (1993), printed p. 158, use the generalized index
\((K_1 : K_2) = [K_1 : K_1 \cap K_2] / [K_2 : K_1 \cap K_2]\) of two commensurable subgroups.
This module defines its additive form `indexRatio P Q` as a rational number. When one of
the relative indices is infinite, Mathlib's `relIndex` is zero and so is the ratio; every
result below that needs commensurability assumes the relevant indices are nonzero.

The basic rules are:

- `indexRatio_self` and `indexRatio_symm`: \((P:P) = 1\) and \((Q:P) = (P:Q)^{-1}\).
- `indexRatio_eq_of_le`: the ratio may be computed over any common subgroup \(D\) of finite
  index, as \([P:D]/[Q:D]\).
- `indexRatio_eq_of_ge`: it may also be computed in a common supergroup \(Z\) in which both have
  finite index, as \([Z:Q]/[Z:P]\).
- `indexRatio_mul`: the cocycle rule \((P:Q)(Q:R) = (P:R)\) for pairwise commensurable groups.
- `relIndex_eq_ker_mul_map` and `indexRatio_eq_ker_mul_map`: for a homomorphism \(f\), the
  index of \(D \le P\) is the product of the index of the kernel parts and the index of the
  images. Hence the generalized index is multiplicative along the kernel and image of \(f\).
  This replaces the Fubini argument of Bushnell–Kutzko (5.1.3).
- `indexRatio_map_of_injective`: injective homomorphisms preserve the ratio.

The final theorem `indexRatio_mul_eq_sq_of_exact` is the bookkeeping of the proof of
Bushnell–Kutzko (5.1.2), printed pp. 159–160, in abstract form. Suppose a map \(f\) has
kernel meeting the dual \(H^d_i\) of \(H_i\) exactly in \(a(J_i)\), and \(f(H^d_i) = O_i\). Suppose
\(J_i\) meets the kernel of \(a\) in \(Q_i\). If duality reverses the indices of the \(H_i\) and
relates those of the \(O_i\) to those of the \(Q_i\), then \((J_1:J_2)(H_1:H_2) = (Q_1:Q_2)^2\).
The proof applies the kernel–image rule to \(f\) on the duals and to \(a\) on the \(J_i\).
