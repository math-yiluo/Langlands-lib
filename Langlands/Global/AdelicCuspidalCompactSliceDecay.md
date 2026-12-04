# Rapid decay of compact Levi slices

`HasUniformCompactSliceBound K rho ψ e` says that one constant `B ≥ 0`
bounds the weighted slices `‖ψ (m k)‖ · H(m)^e` for all `k` in the
compact subgroup `K`, at a suitable representative `m` of each class of
the norm-one rational Levi quotient. Here `H` is the adelic height of the
matrix representation `rho`.

`exists_uniformWeightedBound_of_cuspidalCompactSlices` assumes that `K` is
maximal compact in `G(𝔸)` and that its inverse image under the Levi
embedding is maximal compact in `M(𝔸)`. The second condition does not follow
from the first: for the block Levi `GL₂ × GL₁` of `GL₃(ℝ)`, the orthogonal
group of a positive definite form with a nonzero cross term between the
blocks meets the Levi in a proper subgroup of a maximal compact. The proof
uses the Levi maximality for the uniform derivative growth of the Levi
slices. The matrix representation `rho` has positive dimension `N`. The
inducing function `ψ` is automorphic along the parabolic for the infinite
part of `K` and `rho`, and each translate `m ↦ ψ (m k)`, `k ∈ K`, is a cusp
form on the Levi for the same data. Under these hypotheses the theorem proves
`HasUniformCompactSliceBound` for every real height exponent.

The finite-dimensional space of compact translates has a basis of
translates with continuous coefficient functions on the compact
subgroup. For each basis translate the elliptic derivative bound
and cuspidal rapid decay give the desired weighted estimate on the
common set of norm-one representatives. The ambient matrix height
on the Levi is the height of the restricted representation. Boundedness
of the finitely many compact coefficients then gives the uniform bound.

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.1, p. 645 (PDF
p. 42; `moeglin-waldspurger-1989-residual-spectrum`), state the
dominant-contour formula for the scalar product of two wave packets. They
identify it with the `L²` inner product by Langlands, *On the Functional
Equations Satisfied by Eisenstein Series*, Lemma 4.6(ii)
(`langlands-1976-functional-equations-eisenstein-series`). The unfolded
expression there, (4.q), uses the compactly supported tests of the
definition of `D(V,W)` in §3. The uniform bound of this module is an input to
the absolute convergence of that unfolding. For the underlying cusp
estimates see Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein
Series*, I.2.12 and its Corollary, and I.2.18.
