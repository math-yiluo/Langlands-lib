# The nilradical estimate for the Schwartz constant term

`Langlands.RealReductive.constantTermXiEstimate` proves
`Langlands.RealReductive.ConstantTermXiEstimateStatement` for arbitrary linear
real reductive groups, parabolic pairs, ambient and Levi Iwasawa coordinates,
and Haar measures on the nilradical. The source of the estimate is
Harish-Chandra, *Harmonic analysis on real reductive groups I. The theory of
the constant term*, J. Funct. Anal. 19 (1975), 104–204, §10, Lemma 2, printed
p. 130, proved there in §31. The statement module explains the normalization
and the separated powers. The proof here proceeds by spherical integration.

Write $L=MA$, $m\in{}^0L$, $a=\exp Y$ for $Y$ in the split zero part,
$z=ma$, and $W_{d,s}=\Xi_d(1+\sigma_G)^{-s}$. For each $r\ge0$ we obtain
$s,C'$ independent of $m,Y$ such that $n\mapsto W_{d,s}(nz)$ is integrable and

$$
 e^{-\rho(Y)}\int_N W_{d,s}(nz)\,dn
 \le C'\Xi_{d_L}(m)(1+\sigma_L(m))^{-r}(1+\sigma_G(a))^{-r}.
$$

## Reversing the order of the factors

`ParabolicPair.exists_xiFiber_le` in `ParabolicXiMoment` gives
coordinates $d_M$ on $M$ and an exponent $t$ by combining parabolic spherical
induction with the localization argument in `SphericalXiLocalization`.
Apply the bound at $z^{-1}$ in the Levi slice. Its split functional is
$-\rho(Y)$ by additivity, and its $M$ component is $m^{-1}$. The spherical
function is invariant under inversion. On $N$, Haar measure is right invariant
by `isMulRightInvariant_nilradical`, hence inversion invariant. Replacing $n$
by $n^{-1}$ gives $W_{d,t}(z^{-1}n^{-1})=W_{d,t}(nz)$.

Thus the nonnegative integral, multiplied by $e^{-\rho(Y)}$, is bounded by
$C\Xi_{d_M}(m)$. The multiplier is positive and the integrand is continuous
and positive. `integral_of_finite_bound` deduces integrability and passes the
bound to the real integral. This proves `exists_left_integral`.

## Spending the extra powers

By `exists_weight_le_leviXi` in `ParabolicXiComparison` there are $b,B\ge0$
with $\Xi_{d_M}(m)p^{-b}\le B\Xi_{d_L}(m)$, where $p=1+\sigma_L(m)$.
Both Levi lengths equal the ambient length. Set $q=1+\sigma_G(a)$.
By `length_separate` in `ParabolicLengthBounds`, both $p,q$ are bounded by
$L_0(1+\sigma_G(nz))$ with $L_0>0$ independent of $n,m,Y$.

Take $s=t+b+r+r$ and $D=L_0^b L_0^r L_0^r$. Applying monotonicity of
nonpositive powers three times gives `extract_decay`,

$$
 W_{d,s}(nz)\le Dp^{-b}p^{-r}q^{-r}W_{d,t}(nz).
$$

The right side is integrable in $n$. Integrate the inequality and apply
`exists_left_integral` and the Levi comparison. The required constant is
$C'=DCB$. This includes $r=0$ and does not require the Levi coordinates to be
compatible with the ambient coordinates.
