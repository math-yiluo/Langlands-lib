# Transposition of Cartier series expansions

Let $C=C_p(k)$ for a perfect algebraically closed field of characteristic $p$. For $z\in C\otimes_k C$, `nest` regards the first factor as coefficients and the second as the outer series variable, producing an element of $C_p(C)$. Consider both orders of the tensor factors. Assume both series are projectable, the first satisfies `NormOne k`, and their covector projections have diagonal expansions by matrices $a,b$ supported in a common finite square. Then `transpose_of_expansions` proves $b_{ij}=a_{ji}$.

This comparison is derived for applying covector projection to a Cartier pairing. On pure tensors, the iterated coefficients of `nest` are products of the coefficients in the two factors. Additivity gives `coeff_nest_swap` for all tensors, so equality after nesting implies equality after interchanging factors and nesting again.

To reconstruct the first series, form `squareProduct` in the tensor product from the factors
$$E_p(a_{ij} X^{1/p^i}Y^{1/p^j}).$$
Each argument is nilpotent. Functoriality of the Artin–Hasse value and the balancing relation on pure tensors identify the two orders after nesting with the products for $a$ and its transpose. Each nested factor satisfies the required norm identities and projects to a spike. By `Expands.eq_squareSum`, the first product has the prescribed projection, so `NormOne.eq_of_project_eq` identifies it with the first nested series. After exchanging the factors, we obtain the same finite sum for $b$ as for the transpose of $a$. The result follows from `squareSum_injective`.
