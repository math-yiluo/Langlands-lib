# Recovering the local values of the finite cup product

The input from `TateCocycle` is an idèle-valued cocycle $T(a,r)_x$,
where $a,r$ belong to the global quotient $Q$ and $x$ is a place above
$S$. This calculation implements the Kummer and cup-product part of the
local comparison in Kaletha, *Global rigid inner forms* (2018), §3.3.
Write $\pi$ for `readIdele` at $v$, $p$ for the map from the local
absolute group to $Q$, and $n$ for the exponent.

Choose a reference place $b$ above $S$. Multiply the image of the chosen
global root of the ratio at $(x,b)$ by an $n$th root of $\pi T(a,r)_b$.
The result $R(a,r,x)$ has $n$th power $\pi T(a,r)_x$ because the idèle
ratio is principal. The ratio of two such entries at $x,y$ is the image
of the global root at $(x,y)$ by the transitivity of `PlaceRatios`.

For $s=p(\sigma)$ form the mixed differential
$$
 \Delta(\sigma,a,r,x)=
 \frac{\sigma R(a,r,s^{-1}x)\,R(s,ar,x)}{R(sa,r,x)\,R(s,a,x)}.
$$
Equivariance of $\pi$ and the cocycle equation for $T$ give
$\Delta^n=1$. Taking ratios at two places commutes with this formula and
recovers the image of `KummerLift.delta`.

Put $t=p(\tau)$ and $x=q\dot u$ for $u\in S$. The table `raw` has
entry $\Delta(\sigma,t,(st)^{-1}q,x)$. In the product defining the
finite cup, change variables from $r$ to $q=str$. Each factor on
extension to the local closure is now a ratio of this entry to the
corresponding value at $b$. The denominator is independent of $u$ and
has weight one by `weight_column`. This proves `weight_raw`.

For the action in `LocalCupWeights`, write $\partial$ for the
multiplicative cochain differential. The locally constant cochain
`contracted` is $A_\sigma(q,u)=R(s,s^{-1}q,q\dot u)$. Substitution gives
$$
 (\partial A)_{\sigma,\tau}(q,u)=
 \Delta(\sigma,t,(st)^{-1}q,x)\,R(s,t,x).
$$
The last factor depends on $q,u$ through $x$ alone. This will allow
cancellation after correcting $A$ to have values in $\mu_n$.
