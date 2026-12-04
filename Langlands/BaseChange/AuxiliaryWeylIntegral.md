# Integrality of Weyl discriminants

The Weyl discriminant `D(γ) = weylDiscriminant γ` of `γ ∈ GL_n(F)` is the
coefficient of `X^n` in the characteristic polynomial of `Ad(γ) - 1` on
`M_n(F)` (Henniart–Lemaire, II.2.10). This module proves that for an
integral matrix over a nonarchimedean local field whose residue is regular
semisimple, `D` is a unit. It is used to evaluate the first transfer factor
`Δ^{H,1}` of Henniart–Herb, *Automorphic induction for GL(n)*, §3.2 (printed
p. 139), on the supports of the auxiliary tests used here, which follow their
Appendix A.1–A.2.

## Statements

* `adMat X`: for `X ∈ GL_n(R)` over a commutative ring, the
  `n² × n²` matrix with entries `X_{p₁ q₁} (X⁻¹)_{q₂ p₂} - δ_{pq}`.
* `weylDiscriminantRing X`: the coefficient of `X^n` in its characteristic
  polynomial.
* `weylDiscriminant_eq_ring`: over a field this is `weylDiscriminant`.
* `adMat_map`, `map_weylDiscriminantRing`: both commute with ring
  homomorphisms.
* `weylDiscriminant_integralMap`: for `X ∈ GL_n(O)`, `D(X)` is the image of
  `weylDiscriminantRing X ∈ O`.
* `valuation_weylDiscriminant_eq_one`: if the residue of `X ∈ GL_n(O)` is
  regular semisimple, then `D(X)` has valuation one.

## Proof

By `toMatrix_linearAdjoint_sub_one_apply`, `adMat γ` is the matrix of
`Ad(γ) - 1` in the basis of matrix units, so its characteristic polynomial is
that of `Ad(γ) - 1` (`LinearMap.charpoly_toMatrix`). Entrywise application of
a ring homomorphism to `X` and `X⁻¹` maps `adMat X` entrywise, and
characteristic polynomials commute with ring homomorphisms. So the residue of
`weylDiscriminantRing X` is the Weyl discriminant of the residue of `X`,
which is a unit when the residue is regular semisimple
(`det_ordinaryWeylDifferential`). An element of `O` with nonzero residue is a
unit, hence has valuation one.
