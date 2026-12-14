# Regular local support on the two sides at one split place

Let $v$ be a place of the totally real field $E$ over a rational prime $q$, split in $F$, and choose $p$ over $v$. Use an algebra chart $F_p\otimes_F A\simeq\Delta$ for the central simple completion of the global division algebra. Regularity means separability of the reduced characteristic polynomial.

`HasSplitRegularSupport` requires the following of finite functions $\varphi$ on the division side and $f$ on the unitary side.

* If $\varphi_p(x)\varphi_{c(p)}(y)\ne 0$, the image of $x\theta_p(y)$ in $\Delta^\times$ is regular. Here $\theta_p$ is `divisionLocalInvolution`.
* If $f_v(y)\ne 0$, the projection of $y$ under the inverse split graph isomorphism followed by the chart at $p$ is regular.

## Origin and proof

`HasSplitRegularSupport.global` extracts the support argument of `regularSupport_of_splitChartPair` from the specific choice of test. Assume factorizations retaining $q$ and the places over it, with unitary factor at $q$ the product of the $f_v$ over that prime. Each of the two relevant CM factors is nonzero wherever the adelic test is nonzero, by `IsAdelicFactorization.exists_exterior`. The formula `atPlace_mul_divisionAdelicInvolution_finite` identifies their twisted product with the local twisted norm, giving `HasRegularTwistedNormSupport`. Factoring the unitary product at $v$ gives regularity on its projected support. By `isRegular_of_splitUnitarySupport` every contributing rational unitary point is therefore regular. This argument allows a matrix algebra for $\Delta$ and does not require matching or a character condition.

For a division chart, `IsSplitChartPair.hasSplitRegularSupport` applies the two support properties of `SplitDivisionExceptionalTests` to the product of the two factors and to their convolution.
