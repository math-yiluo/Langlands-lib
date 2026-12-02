# Proof of `SquareIntegrableCoefficientRapidDecayStatement`

Lean module: `Langlands.BaseChange.SquareIntegrableCoefficientRapidDecayProof`. The module proves

`theorem squareIntegrableCoefficientRapidDecay :
    SquareIntegrableCoefficientRapidDecayStatement.{u, uV}`

the proposition of `Langlands.BaseChange.SquareIntegrableCoefficientRapidDecayStatement`: for a
nonarchimedean local field `F`, `n : ℕ` and a representation `π` of `GL_n(F)` on a complex space
with `IsSquareIntegrable π`, every coefficient `g ↦ ℓ(π(g) v)` with `ℓ` a smooth functional
satisfies, for every real `r`, a bound
`|ℓ(π(g) v)| ≤ c · minorSphericalWeight F n g · (1 + matrixHeight F n g)^(-r)` on
`ker |det|`. This is Waldspurger's Corollary III.1.2 (J.-L. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003),
printed p. 263, literature ID `waldspurger-2003-plancherel`) for the matrix group, with `Ξ`
replaced by the minor weight.

## Proof

The proof transfers the Library's theorem on actual rational points,
`HarishChandraSchwartz.rationalSquareIntegrableRapidDecay` (Corollary III.1.2 for the rational
points of a connected reductive group, with `Ξ = rationalXi` and `σ = rationalHeight`), along the
isomorphism `e F N : rationalPoints (G F N) ≃ₜ* GeneralLinear N F` of
`Langlands.BaseChange.GeneralLinearActualPoints`. The dimension is called `N` in the proof.

1. **Rank zero.** For `N = 0` the group is trivial, `minorSphericalWeight F 0 1 = 1` (empty
   product) and `matrixHeight F 0 1 = 0` (`matrixHeight_zero_dim`), so `c = |ℓ(π(1) v)|` works.
2. **The representation on actual points.** For `0 < N` put `π' = π ∘ e F N`, a representation
   of `H = rationalPoints (G F N)`. Let `μH` be a Haar measure on `H ⧸ Z(H)` (Borel). The
   hypothesis `IsSquareIntegrable π` at the image measure of `μH` under the central quotient
   isomorphism `centralQuotientCongr (e F N)` and the published
   `isSquareIntegrableModCenter_comp_continuousMulEquiv` give that `π'` is square integrable
   modulo the center of `H` for `μH`.
3. **Modulo the split component.** The scalar torus
   `GroupScheme.GeneralLinear.scalarTorus (Fin N) (CommRingCat.of F)` is the split component of
   `G F N` (`GroupScheme.GeneralLinear.scalarTorus_isSplitComponent`); its rational points `A`
   form a closed central subgroup (`HarishChandraSchwartz.isClosed_range_splitComponent`) with
   `Z(H) / A` compact (`HarishChandraSchwartz.compactSpace_center_quotient_splitComponent`). For a
   Haar measure `μA` on `H ⧸ A`, the published
   `Plancherel.centralSubgroupCoefficientLpComparison` turns square integrability modulo the
   center into `Plancherel.IsSquareIntegrableModCentralSubgroup A π' μA`.
4. **Decay on actual points.** `HarishChandraSchwartz.rationalSquareIntegrableRapidDecay`,
   applied to `G F N` with the diagonal maximal split torus
   (`GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus`), the cocharacter `ν₀ F N`,
   `K₀ F N` in both roles, the published `GL_N` instances
   `HarishChandraSchwartz.generalLinearSimultaneousBasis` and
   `HarishChandraSchwartz.generalLinearCartanCovering`, the matrix representation `ρ F N` and
   the split component, gives: for `v`, a smooth functional `ℓ'` of `π'` and `r'`, a constant `c`
   with `|ℓ'(π'(h) v)| ≤ c · Ξ(h) · (1 + rationalHeight (ρ F N) h)^(-r')` for all `h` in
   `Plancherel.rationalCommonNormKernel (G F N)`.
5. **Back to matrices.** Given `v`, a smooth functional `ℓ` of `π` and `r`, the same linear form
   is smooth for `π'` (`isSmoothVector_dual_comp_continuousMulEquiv_iff`). Take `D` and `C` from
   `exists_rationalXi_le` (`Langlands.BaseChange.GeneralLinearActualXiBound`) and `c` from step 4
   with `r' = r + D`. For `y` with `|det y| = 1` put `h = (e F N)⁻¹ y`; then `h` lies in the
   common norm kernel (`mem_rationalCommonNormKernel_iff`), `π'(h) = π(y)`, and
   `rationalHeight (ρ F N) h = matrixHeight F N y` (`rationalHeight_ρ`). Hence

   `|ℓ(π(y) v)| ≤ max(c, 0) · C · minorSphericalWeight F N y · (1 + σ)^D · (1 + σ)^(-(r + D))
     = max(c, 0) · C · minorSphericalWeight F N y · (1 + σ)^(-r)`

   with `σ = matrixHeight F N y ≥ 0`, using `Ξ(h) ≥ 0` and
   `(1 + σ)^D (1 + σ)^(-(r + D)) = (1 + σ)^(-r)` (`Real.rpow_add`).

The constant of the conclusion is `max(c, 0) · C`.
