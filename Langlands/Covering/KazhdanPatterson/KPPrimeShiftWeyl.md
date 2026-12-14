# Weyl factor of the prime block shift

`KPPrimeShiftWeyl` is the positive normalization identity needed in `KPPrimeJordanShift` for the unit comparison of Kazhdan–Patterson, *Towards a generalized Shimura correspondence*, §5. The proof `kpPrimeShiftWeyl` works over characteristic-zero nonarchimedean local fields and needs only positive dimension $d$.

Suppose $g=su$ is a topological Jordan decomposition with $s^n$ scalar, $g^n$ regular semisimple, and $n$ prime to the residue characteristic. Let $g,u,b$ be integral units with $g,b$ irreducible modulo the maximal ideal and
\[
 u=\eta(I+\pi^a b),
\]
where $\eta$ is a principal scalar unit, $\pi$ a uniformizer and $a\ge 0$. Write $q$ for the residue cardinality and $\Delta$ for the square root of the normalized absolute value of the Weyl discriminant. Then
\[
 \Delta(g^n)q^{(d-1)ad/2}=\Delta(g).
\]

By `valuation_weylDiscriminant_eq_one`, the factors of $g$ and $b$ are both one. Multiplying $b$ by $\eta\pi^a$ preserves the discriminant and gives determinant of absolute value $q^{-ad}$. Adding $\eta I$ then gives $u$. The identity `weylDiscriminant_mul_det_pow_eq_of_add_scalar` shows that the absolute discriminant of $u$ equals $q^{-ad(d-1)}$, since $u$ has unit determinant. The absolute value of the uniformizer follows by transporting the order calculation `ord_coe_of_irreducible` through the canonical $p$-adic realization. Finally $g^n$ differs from $u^n$ by a scalar, and `kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime` applies to $u$ by the convergence condition in the Jordan decomposition. Taking square roots gives the identity with `cyclicInducedSlopeScalingFactor`.
