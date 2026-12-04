# The transfer factor at integral elements with a regular residue

Let `E/F` be a cyclic extension of nonarchimedean local fields of degree `d`
with generator `σ`, `b` an integral basis (`IsIntegralBasis b`), `m ∈ ℕ`,
and `w ∈ GL_m(O_E)` such that the residue of the restriction
`ι(w) = restrictionIntegral w ∈ GL_{md}(O_F)` has a separable characteristic
polynomial. This module evaluates the transfer factor
`Δ = inductionTransferFactor b κ σ e₀` of Henniart–Herb, *Automorphic
induction for GL(n)*, §§3.2–3.3 (printed pp. 139–140), at `w`; in the auxiliary
construction used here, which follows their Appendix A.1–A.2, the elements of
the support are scalar multiples of such `w`.

## Statements

* `IsIntegralBasis.integerMap`: the ring homomorphism `O_F → O_E`
  (`integerMap_coe`); it is local (`isLocalHom_integerMap`).
* `valuation_eq_one_of_isUnit`, `isUnit_of_residue_ne_zero`: units of `O`
  have valuation one; elements with nonzero residue are units.
* `valuation_norm_eq_one hb`: the norm `N_{E/F}(x)` of a unit `x` of `O_E` has
  valuation one.
* `residueNormalizedAbsoluteValue_eq_one`: valuation one gives normalized
  absolute value one.
* `valuation_cyclicResultantProduct_eq_one_and_separable`: `Δ̃(w)` has
  valuation one, and the residue of `w` has a separable characteristic
  polynomial.
* `restrictionEmbedding_integralMap`: `ι(w)` is the image of
  `restrictionIntegral w`.
* `inductionTransferFactorOne_eq_one`: `Δ^{H,1}(w) = 1`.
* `exists_inductionTransferFactor_eq`: if `e₀ ≠ 0` and
  `σ e₀ = (-1)^{m(d-1)} e₀`, there is `a ∈ Fˣ` with image `e₀ Δ̃(w)` and
  `Δ(w) = κ(a)`.
* `inductionTransferFactor_eq_of_separable`: if moreover `κ` is trivial on
  the units of `F`, then `Δ(w) = Δ(w')` for any two such `w, w'`.

## Proof

1. *Resultants.* Let `P` be the characteristic polynomial of `ι(w)`, monic
   over `O_F`. Over `E`, `P = ∏_{i < d} charpoly(σ^i(w))`
   (`charpoly_restrictionMatrixAlgHom`). Each factor is monic and divides a
   monic polynomial over the integrally closed ring `O_E`, so it has
   coefficients in `O_E` (`IsIntegrallyClosed.eq_map_mul_C_of_dvd`); write
   `Q_i` for these integral factors. Reducing modulo the maximal ideal of
   `O_E`, the product of the reductions of the `Q_i` is the image of the
   residual characteristic polynomial of `ι(w)` under `k_F → k_E`, hence
   separable. So the reductions of the `Q_i` are pairwise coprime
   (`Polynomial.Separable.isCoprime`), their resultants are nonzero
   (`Polynomial.resultant_ne_zero`), and the resultants `r(σ^i w, σ^j w)` of
   the `Q_i` have nonzero residue (`Polynomial.resultant_map_map`), hence
   valuation one. `Δ̃(w)` is their product. The factor `Q_0` is the
   characteristic polynomial of `w`, so its reduction is separable.
2. *First factor.* By `valuation_weylDiscriminant_eq_one`, the Weyl
   discriminants of `ι(w)` and of `w` have valuation one. The norm of a unit
   `x` of `O_E` is the determinant of the matrix of multiplication by `x` in
   `b`, which is integral (`IsIntegralBasis.leftMulMatrix_mem_iff`); with the
   norm of `x⁻¹` this gives valuation one. So both absolute values in
   `Δ^{H,1}` are `1`.
3. *Second factor.* Since `Δ̃(w) ≠ 0`, `e₀ Δ̃(w)` is the image of some
   `a ∈ Fˣ` (`exists_algebraMap_eq_mul_cyclicResultantProduct`), and
   `Δ^{H,2}(w) = κ(a)`. For `w, w'`, the quotient `a / a'` has image
   `Δ̃(w)/Δ̃(w')` of valuation one, so `a / a'` is a unit of `O_F` and
   `κ(a) = κ(a')`.
