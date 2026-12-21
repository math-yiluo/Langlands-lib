# Positive definite matrices: commutation, roots and logarithms

The declarations live in the namespace `Langlands.Endoscopy.Data.OutKernel`. They work with
positive definite invertible complex matrices and with the real powers `positivePower g hg r` of
`Langlands.Group.AlgebraicPolar`, computed in a Hermitian spectral basis. They give the
noncompact (polar) part of the proof of `Langlands.Endoscopy.Data.OutKernelStatement`.

## Centralizers and commutation

- `isPolynomiallyDefined_centralizer`: the centralizer of any set $S$ of invertible matrices is
  `IsPolynomiallyDefined`. It is cut out by the entries of $g y - y g$, $y \in S$, which are
  polynomial in the entries of $g$.
- `commute_positivePower`: if $h$ commutes with a positive definite $g$, then $h$ commutes with
  every real power $g^r$. Positive powers stay inside a polynomially defined subgroup
  (`positivePower_mem`); apply this to the centralizer of $h$.
- `posDef_mul_of_commute`: the product of two commuting positive definite matrices $a, b$ is
  positive definite. Write $a = s^2$ with $s = a^{1/2}$. Then $s$ commutes with $b$ and
  $ab = s b s$ with $s$ Hermitian.
- `commute_of_commute_pow`: if $h$ commutes with $a^k$ ($k > 0$), then $h$ commutes with $a$.
  The matrix $a$ is the $1/k$-th positive power of $a^k$, taken in the same spectral basis
  (`conjugatedPower_congr`). Positive powers stay in the centralizer of $h$, which is polynomially
  defined (`conjugatedPower_mem`).
- `eq_of_pow_eq`: two positive definite matrices with the same $k$-th power ($k > 0$) are equal.
  By the previous item they commute, so $a b^{-1}$ is positive definite and of finite order. A
  compact subgroup contains no positive definite element other than $1$
  (`Langlands.Group.MatrixPolarCompact.eq_one_of_posSemidef`).

## The exponential and the logarithm

- `posDef_expUnit_of_isHermitian`: $\exp X$ is positive definite for Hermitian $X$, since it equals
  $\exp(X/2)^* \exp(X/2)$.
- `eq_of_forall_exp_one_div` and `eq_of_exp_eq`: the exponential is injective on Hermitian matrices.
  If $\exp A = \exp B$, then $\exp(A/(k+1))$ and $\exp(B/(k+1))$ are positive definite with equal
  $(k+1)$-st powers, so they are equal by `eq_of_pow_eq`. Comparing the derivatives at $t = 0$
  along the sequence $t = 1/(k+1)$ gives $A = B$.
- `posLog g hg` is the logarithm $U \operatorname{diag}(\log \lambda_i) U^*$ of a positive definite
  $g = U \operatorname{diag}(\lambda_i) U^*$. It is Hermitian (`posLog_isHermitian`) and
  $\exp(t \log g) = g^t$ (`exp_smul_posLog`, `expUnit_smul_posLog`), so $\exp(\log g) = g$
  (`expUnit_posLog`).
- `commute_of_forall_commute_expUnit_smul`, `commute_posLog`: a matrix commuting with every
  $\exp(tY)$ commutes with $Y$. Hence an invertible matrix commuting with $g$ commutes with
  $\log g$, because it commutes with every $g^t = \exp(t \log g)$.
- `posLog_mem_lieSubmodule`: if $g$ is a positive definite element of a closed polynomially defined
  subgroup $H$, then $\log g$ lies in the Lie algebra `lieSubmodule H`, because
  $\exp(t \log g) = g^t \in H$ for all real $t$ (`positivePower_mem`).
