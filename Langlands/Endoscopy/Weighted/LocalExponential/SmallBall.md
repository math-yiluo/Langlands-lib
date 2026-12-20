# Exponentiation on a small ultrametric ball

This is the analytic argument for the radius $R^{p-1}=\|p\|$ in characteristic zero. `factorial_bound` factors $n!$ into its $p$-power and prime-to-$p$ parts and uses the strict Legendre bound for positive $n$ to obtain $R^{n-1}\leq\|n!\|$. The factorial estimate gives convergence of the exponential on the open ball of radius $R$.

In an ultrametric normed algebra, subtraction of successive products bounds $\|x^n-y^n\|$ by $s^{n-1}\|x-y\|$ for positive $n$ and $\|x\|,\|y\|\leq s$. The exponential tail starting in degree two therefore has Lipschitz constant at most $s/R$ for $s<R$. For $s=\|y-1\|$, subtracting this tail from $y-1$ gives a contraction of the closed ball of radius $s$ into itself. Completeness gives a fixed point $x$ with $\exp x=y$.

For any $x$ in the open ball, the exponential identity on commuting elements gives $\exp(p^m x)=(\exp x)^{p^m}$. Differentiability at zero with derivative the identity now gives

$$p^{-m}((\exp x)^{p^m}-1)\longrightarrow x.$$

This recovers the exponent directly from the exponential.
