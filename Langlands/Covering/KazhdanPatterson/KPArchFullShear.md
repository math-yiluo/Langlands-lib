# Shear cancellation after full compact averaging

Fix an infinite place model $P$ and write $p$ for its projection to the determinant-norm-one factor and $q$ for its complementary projection. `HasZeroShearIntegral` requires
$$
 \int f(n(x) q(u))\,d\nu(x)=0
$$
for every $u$, where $n(x)$ is the upper shear inserted at $P$.

`HasZeroShearIntegral.fullAverage` shows that this condition persists under `fullAverage` for a smooth compactly supported test which is already bi-unitary at $P$. The argument uses the description of the standard compact in mixed coordinates. Its projection under $p$ lies in the inserted unitary group. Commutation of the two factors gives
$$
 k(n(x)q(u))l=p(k)\big(n(x)q(kul)\big)p(l).
$$
Thus every compact translate has vanishing integral by the local invariance and the hypothesis at $kul$.

For the interchange of integrals, let $a,b$ vary continuously over a compact parameter space with respective images $A,B$. If $f(a^{-1} n(x) v b)$ is nonzero, $n(x)$ belongs to the compact set $A\operatorname{tsupp}(f)B^{-1}\{v^{-1}\}$. Taking the upper entry puts $x$ in a fixed compact set. The joint integrand is therefore continuous with compact support, so Fubini applies.

`fullAverage_signed_shear` applies this to `signedKernel` with the signed `placeMass` relation for the chosen place. Local bi-invariance and the initial vanishing are `signedKernel_invariant` and `signedKernel_shear`.
