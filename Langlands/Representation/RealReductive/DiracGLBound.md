# The Dirac inequality for `𝔤𝔩_n(ℂ)` on highest weight vectors

Module: `Langlands.Representation.RealReductive.DiracGLBound`, namespace
`Langlands.RealReductive.DiracGL`.

## Main result

`dirac_bound`: let `π` be a representation of the real Lie algebra `𝔤𝔩_n(ℂ)` by skew-Hermitian
operators on a complex inner product space `V` (`Dirac.IsSkewRepresentation`), with Casimir
operator `Dirac.casimirOperator π pFrameFin kFrameFin = c` (`c` real), and let `κ` be a
representation of the complex Lie algebra `𝔤𝔩_n(ℂ)` on `V` with `κ(Y) = π(Y)` for
skew-Hermitian `Y`. If a finite-dimensional `κ`-stable subspace `W₁` contains a highest weight
vector of real weight `η` and `τ` makes `p ↦ η(τ p) - ρ(τ p)` decrease (`ρ = glRho n`), then
`c + 4 ∑_p ρ_p² ≤ ∑_p (η(τ p) - ρ(τ p) + ρ_p)²`.

## Proof

1. The spin representation `spinRep n Z = spinC Z` (as an endomorphism of `ℂᴺ`,
   `N = cliffordDim (n * n)`) is a Lie algebra homomorphism (`spinC_lie`), with a highest weight
   vector `s` of weight `ρ` (`exists_spin_hw`, from `exists_spin_lowest`, `spinC_upper`,
   `spinC_diag`).
2. `W₂ = ker(casimirEnd (spinRep n) - c_S)` with `c_S = casimirValue ρ` is a subrepresentation
   (`casimir_eigen_stable`, from `casimir_commute`) containing `s` (`casimirEnd_hw`).
3. The PRV theorem `Langlands.Archimedean.GLPRV.prvComponent`, applied to the restrictions of
   `κ` to `W₁` and of `spinRep n` to `W₂` (`BGChase.restrictLie`,
   `isHighestWeightVector_restrict`), gives `x ∈ W₁ ⊗ W₂`, a highest weight vector of weight
   `a = (η - ρ)∘τ` for `σ₁ ⊗ 1 + 1 ⊗ σ₂` (`glRho_rev`: `ρ(n - 1 - p) = -ρ(p)`).
4. `tensorEmb : W₁ ⊗ W₂ → (Fin N → V)`, `w ⊗ t ↦ (t_i w)_i`, is injective
   (`TensorProduct.piScalarRight` and flatness, `tensorEmb_injective`) and intertwines the
   tensor product action with `diagOp κ Z = κ(Z) ⊗ 1 + 1 ⊗ σ(Z)` (`tensorEmb_tensorLie`).
5. For `w = tensorEmb x ≠ 0`:
   `Dirac.diagonalCasimir w = ∑_{p,q} Δ(E_pq) Δ(E_qp) w = casimirValue a · w`
   (`diagonalCasimir_eq`, using `κ = π` and `spinC = spinMatrix` on `kFrameFin`, and
   `sum_kFrameFin_sq`; then `tensorEmb_casimir` and `casimirEnd_hw`);
   `leftTensor (casimirOperator …) w = c w`;
   `rightTensor (spinCasimir …) w = c_S w` (`toLin_spinCasimir`: the spin Casimir is
   `casimirEnd (spinRep n)`, and `rightTensor_tensorEmb`).
6. Part (2) of `Langlands.RealReductive.Dirac.diracInequality` (with `isCartanFrame` and
   `isCliffordFamily_cliffordFamily`) gives
   `0 ≤ Re ⟨(casimirValue a - c - c_S) w, w⟩ = r ∑_i ‖w_i‖²` with
   `r = ∑_p (a_p + ρ_p)² - 4 ∑_p ρ_p² - c` (`casimirValue_ofReal`, `sum_add_sq`,
   `re_tensorInner_smul`), and `∑_i ‖w_i‖² > 0` (`sum_norm_sq_pos`), so `r ≥ 0`.
