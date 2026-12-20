# Descent of the semidirect product power

`twistedPower` proves `TwistedPowerStatement`. Write $e$ for rational
extension, $x=j(\delta)$ and $u_n$ for the first coordinate of $x^n$.

The left and right chart formulae follow by applying the equivalence
`B.chart o` to the corresponding coordinate identities. On the right,
$og=\operatorname{ad}(o)(g)o$ accounts for the twist. The compatibility
of $\varphi(\theta)$ with $e$ cancels the extra $t^{-1}t$ in the product.

The proof uses two inductions on the recurrence

$$u_{n+1}=u_1\varphi(\theta)(u_n).$$

First, `left_pow_mem` shows that every $u_n$ lies in the given stable
subgroup $J$. Second, for each $\sigma$ in the Galois group,
`left_pow_error` gives $\sigma(u_n)=u_n c_n$ with $c_n$ central and
$c_n^b=1$. For the first coordinate, `chart_error` computes the error as
$(\sigma(t)t^{-1})^{-1}$ using that $e(g)$ is fixed. The induction takes
$c_{n+1}=c_1\varphi(\theta)(c_n)$. Automorphisms preserve the centre,
and centrality allows the two factors to be collected and raised to the
$b$-th power separately.

`pow_eq_inl` projects onto the component group, where $\theta^a=1$, to
write $x^{ab}=\operatorname{inl}(u_a^b)$. By `pow_left_fixed` the point
$u_a^b$ is Galois fixed. Passing to coefficient points and using
`GaloisPoint.mem_range_extend_iff` gives a rational point with this image.
Since $u_a^b\in J$, the point lies in $e^{-1}(J)$. Taking $J$ to be the
whole group and using positivity and coprimality of both exponents gives
the prime-to-$p$ power in the image of the ordinary rational points.
