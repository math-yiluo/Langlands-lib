# The Levi Jacquet integral of a standard section in the chamber

Module `Langlands.Global.Factors.RealTwoBlockJacquetLeviIntegral`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. `additiveJacquetIntegral a f g = ∫ f(w_n u g) ψ_a(u) du` over the upper unipotent group,
with the entry measure `upperStepHaar`, is the Jacquet integral of `RealGodementAdditiveJacquet`.
`realSpectralChamber n` is the set of exponent vectors with strictly decreasing real parts.

## One block

- `blockMap_eq_additiveJacquetIntegral`: in the chamber the block coefficient of
  `RealTwoBlockJacquetLevi` is the convergent Jacquet integral of the standard section
  (`canonicalJacquetMap_agrees`).
- `integrable_additiveJacquetKernel_standardSection`: in the chamber the Jacquet integrand of a standard
  section is integrable (`integrable_additiveJacquetKernel_of_mem_principalSeries`,
  `isStrictlyDominant_characterList`).
- `abs_det_weylLong_mul`: `|det(w_n u m)| = |det m|`. `halfModulusExp_weylLong_mul`: hence the half
  modulus of `diag(w₁ u₁ m₁, w₂ u₂ m₂)` is that of `diag(m₁, m₂)`.

## Two blocks

- `standardSection_leviPair_mul_eq_sum`: suppose `profileSlice φ k` decomposes as
  `Σ_j φ(diag(κ₁, y_j) k) e_j(κ₂)` (`exists_decomposition`). Then on `diag(m₁, m₂) k` the standard
  section with exponents `blockCat ζ₁ ζ₂` is the half modulus times
  `Σ_j standardSection ζ₁ (κ₁ ↦ φ(diag(κ₁, y_j) k))(m₁) · standardSection ζ₂ (e_j)(m₂)`
  (`standardSection_leviPair_mul`).
- `leviJacquetKernel a F k m₁ m₂ (u₁, u₂) = F(diag(w₁ u₁ m₁, w₂ u₂ m₂) k) ψ_a(u₁) ψ_a(u₂)`: the kernel
  of the Jacquet integral of the Levi subgroup.
- `leviJacquetKernel_integral`: for `ζ₁`, `ζ₂` in the chambers and a compact profile `φ` of parity
  `blockCat p₁ p₂`, this kernel for `F = standardSection (blockCat ζ₁ ζ₂) φ` is integrable for the
  product of the two entry measures. Its integral is
  `halfModulusExp m₁ m₂ · leviMap a p₁ p₂ ζ₁ ζ₂ (profileSlice φ k) m₁ m₂`. The kernel is a finite sum of
  products of the two block kernels, and Fubini (`integral_prod_mul`) gives the products of the block
  integrals.

This is the Levi step of the direct `GL_N` factorization of the Jacquet integral in
`RealTwoBlockJacquetChamber`, on the region of convergence. It is a calculation with the restriction
formula of `RealTwoBlockJacquetRestriction` and Fubini, internal to the formalization. The normalized
induction in stages behind that restriction formula is the one used in Shahidi, *Whittaker models for
real groups*, Duke Math. J. 47 (1980), proof of Lemma 3.1, p. 121 (PDF p. 23).
