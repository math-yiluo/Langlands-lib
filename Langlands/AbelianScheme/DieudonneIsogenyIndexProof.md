# Comparing the integral Dieudonné cokernel with the full degree

`FiniteDieudonneRealization.isogenyIndex` proves `IsogenyIndexStatement`
for the contravariant realization of the actual $p$-divisible group functor.

Let $f:A\to B$ be the isogeny and let $d>0$ be the rank of its kernel.
The rank annihilates the kernel, so multiplication by $d$ descends to
$g:B\to A$ with both composites equal to multiplication by $d$. The lemma
`scaled_inverse` uses `GroupScheme.descent` for this step. Additivity and
contravariance give

$$
 f^*g^*=d\,\mathrm{id}_{D(A)},\qquad g^*f^*=d\,\mathrm{id}_{D(B)}.
$$

The Witt ring has characteristic zero by its embedding into its fraction
field containing the $p$-adic numbers. Torsion freeness of $D(B)$ then
gives injectivity of $f^*$. Factoring $d=p^r b$ with $b$ a Witt unit gives
$p^r x=f^*(g^*(b^{-1}x))$ for $x\in D(A)$.

Take $n=r+v_p(\deg f)$. The image of $f^*$ contains $p^nD(A)$.
`FiniteDieudonneRealization.kernelOrder` computes the scheme rank of the
kernel on this level as $p$ raised to the natural number value of the
cokernel length. By construction the tower map on this level is the
restriction to $p^n$-torsion. `AbelianScheme.isogenyTorsionKernelOrder`
computes the valuation of the same rank as $v_p(\deg f)$, which proves
the comparison.
