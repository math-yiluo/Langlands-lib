# Local equivariance of the Cayley transform for a twisted slice

`cayleySlice` proves `CayleySliceStatement`. For $X=i(v)$ near zero, $1-X$
is a unit by openness of the units in a complete normed ring. Thus
$a(1-X)=1+X$ determines $a$ uniquely. Faithfulness determines its preimage
in the group. Applying this to $v=(0,y)$ identifies the two charts on the
fixed directions.

Right multiplication by $1-X$ and cancellation give $(1-X)a=1+X$ since
$1-X$ commutes with $1+X$. Applying the product-reversing map to this
identity on the moving directions gives the original equation for the
group element $\theta(e(x,0))^{-1}$, proving its equality with $e(x,0)$. Conjugating the
equation conjugates $X$. Taking the group inverse first replaces $X$ by
$-X$. These two facts give the moving and fixed conjugation identities using
the actions on $i(x,0)$ and $i(0,z)$ respectively. Continuity of the linear
maps permits all comparisons near zero. In particular, the conjugated
coordinates $Cx-x$ and $-Lz$ tend to zero with $x$ and $z$. Injectivity of
$\iota$ gives the fixed conjugation identity in $H$ itself. The four local
identities are

$$
\begin{aligned}
 \iota(b(y)) &= e(0,y), & \theta(e(x,0))^{-1} &= e(x,0),\\
 \iota(m)^{-1} e(x,0) \iota(m) &= e(Cx-x,0), & m^{-1} b(z)^{-1}m &= b(-Lz).
\end{aligned}
$$

With the two `ChartAddition` hypotheses and the given moving equivalence
$C$, `sliceDifferential` now yields the invertible strict derivatives $P,Q$
in left translated coordinates and the equality
$\Delta(C)\Delta(P)=\Delta(Q)$.
