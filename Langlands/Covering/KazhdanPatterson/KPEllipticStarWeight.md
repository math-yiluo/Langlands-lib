# The elliptic Weyl weight of a normalized star comparison

`kpEllipticStarWeight` proves `KPEllipticStarWeightStatement`. Work over a characteristic-zero nonarchimedean local field $F$ containing a primitive $n$th root of unity, with $r,n>0$. Use either Hilbert sign, a cocycle whose determinant twist has the specified torus pairing, and a faithful coefficient character $\epsilon$. Let $\pi$ be admissible on $\mathrm{GL}_r(F)$ with scalar character trivial on $\mu_n(F)$.

Take $x$ in a rational Weyl torus $T$ with $x^n$ regular elliptic. Let $b(t)$ be character values of $\pi$ on the fibre $t^n=x^n$. Put $\Delta(t)=|D(t)|_F^{1/2}$ and let $C$ be the character lift constant. Suppose $A\in\mathbb C$ satisfies the normalized comparison
$$
\Delta(x^n)|n|_F^r A = |n|_F^r C^{-1}
\sum_{t^n=x^n}\Delta(t)b(t)\epsilon(x^*/t^*).
$$
Then $x^*$ is good. Writing $w_T(t)=|D(t)|_F/|W_F(T)|$ for `WeylTorus.integrationWeight`, one has
$$
w_T(x^n)|A|^2=(n/C)^2 w_T(x)|b(x)|^2.
$$

## Derivation

Any element commuting with $x^n$ belongs to $T$, so it commutes with $x$. The commutation theorem for the corrected star lift then gives goodness. The fibre is the scalar orbit of $x$ under the $n$th roots of unity. By `kpStar_scalar_root` the corrected lifts agree throughout this orbit. Scalar translation of character values and uniqueness show that $b$ is constant there, and the discriminant also stays fixed. The elliptic fibre sum is therefore $n\Delta(x)b(x)$. Cancel the nonzero factor $|n|_F^r$, take squared norms using positivity of $C$, and divide both sides by the same rational Weyl denominator.
