# Local quotient mass under commuting perturbations of a Siegel torus point

The theorem `exists_lintegral_perturbed_torus_mul_le_siegelModulus` bounds the
local mass of a measurable, rational-invariant density on the norm-one group.
The integrating region is a compact set translated by `n a x`, where `n`
ranges over a compact set, `a` is a weak Siegel chamber point, and `x` commutes
with `a`. If `x` and its inverse lie in the `N`-th power of a fixed compact set,
the bound is a constant times `c^(2N) δ(a)` times the mass on the norm-one
rational quotient.

The proof uses the sharp chamber conjugate volume estimate
`exists_measure_conj_mul_le`. Let `E` be the integrating compact set, `D` the
compact set containing `n`, and `V` the compact set with `x, x⁻¹ ∈ V^N`. Let
`z = n a x`, and let `Z` be the conjugate by `z` of the image of `E E⁻¹` in the
adelic group. The folding multiplicity is bounded by the number of rational
points in `Z`. Choose a compact identity neighbourhood `W_p` whose difference
set `W_p W_p⁻¹` contains no rational point other than `1`. The translates
`r W_p` indexed by the rational points `r ∈ Z` are then pairwise disjoint, and
they lie in `Z W_p`, not in `Z` itself. So the number of these points is at
most `vol(Z W_p) / vol(W_p)` (`HaarPacking.finite_inter_and_ncard_mul_le`).

It remains to bound the volume of `Z W_p`. The fixed compact set
`W = D⁻¹ W_p ∪ V ∪ W_p` is the right factor that enters this volume bound.
Let `L` be the conjugate of `E E⁻¹` by `a`. Since `x` commutes with `a`,
`z = n x a`, and left translation by `n⁻¹` removes `n`:
`n⁻¹ Z W_p = (x L x⁻¹)(n⁻¹ W_p)` with `n⁻¹ W_p ⊆ W`. Moreover
`x L x⁻¹ W = x (L · x⁻¹ W x) x⁻¹` and `x⁻¹ W x ⊆ V^N W V^N ⊆ W^(2N+1)`.
Haar measure on the adelic group is also right invariant, so conjugation by
`x` preserves volumes, and `vol(Z W_p) ≤ vol(L W^(2N+1))`. A fixed finite
cover of `W²` by right translates gives `vol(L W^(2N+1)) ≤ c^(2N) vol(L W)`
(`exists_measure_mul_pow_le`), and the chamber estimate bounds `vol(L W)` by
a constant times `δ(a)`. The local mass inequality follows by applying
`leftCosetSupportMeasure` to the norm-one quotient. The injection of the
norm-one rational intersection into the ambient rational intersection bounds
the folding multiplicity by the count above.

This estimate extends the local mass argument of
`exists_lintegral_torus_mul_le_siegelModulus`. It is used in the convergence
needed for the unfolding of the partly truncated pairing in E. Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
2011, §5.2, printed p. 320. The Siegel chamber volume convention is that of
J. Arthur, *A trace formula for reductive groups I*, 1978, §6, printed p. 941.
